"""Diagnostic routing, locked after inspecting four calibration rejections."""
import concurrent.futures, json, math, re, time
from pathlib import Path
from pilot import CALIBRATION, HELD, CANDIDATES, GENERIC, source, verify, canonical_rows, digest

HELD_SHA = "1c72cbdcdee0fd82977bf748f027c9038c3fae1e0a3ea691788e2ce0c93b5a91"
K = (1,2,3)

def split_top(text, op):
    depth = 0
    for i, ch in enumerate(text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == op and depth == 0:
            return text[:i].strip(), text[i+1:].strip()
    return None

def norm(text):
    text = " ".join(text.split())
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for i,ch in enumerate(text):
            depth += (ch == "(") - (ch == ")")
            if depth == 0 and i != len(text)-1:
                break
        else:
            text = text[1:-1].strip()
            continue
        break
    return text

def syntax_first(initial, slate):
    # Control: only the initial proposal is visible; it does not read compiler text.
    prior = ["rewrite_reverse", "symmetry", "left", "right", "apply", "rewrite_forward"] if initial.startswith("rw") else ["apply", "symmetry", "left", "right", "rewrite_reverse", "rewrite_forward"]
    return [x for x in prior if x in slate]

def route(initial, diagnostic, slate):
    # Only the first candidate and actual Lean diagnostic may influence rank.
    # No theorem text, case ID, family, positive label or solution is passed in.
    prior = syntax_first(initial, slate)
    first = None
    if initial.startswith("rw") and "Did not find an occurrence of the pattern" in diagnostic:
        first = "rewrite_reverse"
    elif initial == "exact h":
        match = re.search(r"has type\s+(.+?)\s+but is expected to have type\s+(.+?)\n'zr_case'", diagnostic, re.S)
        if match:
            got, want = map(norm, match.groups())
            # A pretty-printed type is not a parsed Lean AST. Fail closed to the
            # unchanged syntax-only order for unsupported/ambiguous shapes.
            left_right = split_top(got, "∧")
            equal = split_top(got, "=")
            goal_eq = split_top(want, "=")
            if got.startswith("∀") or split_top(got, "→"):
                first = "apply"
            elif left_right and norm(left_right[0]) == want:
                first = "left"
            elif left_right and norm(left_right[1]) == want:
                first = "right"
            elif equal and goal_eq and tuple(map(norm, equal)) == tuple(map(norm, reversed(goal_eq))):
                first = "symmetry"
    return ([first] + [x for x in prior if x != first] if first in prior else prior), first

def case(lean, row):
    cid,family,stmt,initial,truth = row
    # All candidates are separately evaluated on the exact same statement. This
    # lets us compute exact blind-order probabilities, rather than pick one RNG.
    seed = verify(lean,stmt,initial)
    slate = {k:v for k,v in CANDIDATES.items() if v != initial}
    ranking, category = route(initial,seed["diagnostic"],slate)
    syntax_order = syntax_first(initial,slate)
    records = {}
    for k,v in slate.items():
        rec = verify(lean,stmt,v)
        # Verification is repeated in a new process; acceptance requires both.
        replay = verify(lean,stmt,v) if rec["accepted"] else None
        rec["replay"] = replay
        rec["verified"] = bool(replay and replay["accepted"])
        if rec["verified"]:
            rec["certificate"] = source(stmt,v)
        records[k]=rec
    generic = verify(lean,stmt,GENERIC)
    generic["replay"] = verify(lean,stmt,GENERIC) if generic["accepted"] else None
    generic["verified"] = bool(generic["replay"] and generic["replay"]["accepted"])
    if generic["verified"]:
        generic["certificate"] = source(stmt, GENERIC)
    good={k for k,v in records.items() if v["verified"]}
    def first_rank(order):
        return min((i+1 for i,k in enumerate(order) if k in good),default=None)
    if not len(good):
        expected = {str(k):0.0 for k in K}
    else:
        n,m=len(slate),len(good)
        expected={str(k):1.0-(math.comb(n-m,k)/math.comb(n,k) if k<=n-m else 0) for k in K}
    return {"case":cid,"family":family,"statement":stmt,"true":truth,"initial_tactic":initial,
            "initial":seed,"diagnostic_route":category,"diagnostic_order":ranking,
            "syntax_order":syntax_order,"diagnostic_first_rank":first_rank(ranking),
            "syntax_first_rank":first_rank(syntax_order),"blind_expected":expected,
            "repairs":records,"generic":generic}

def run(lean, output):
    assert digest(canonical_rows(HELD)) == HELD_SHA, "held cohort changed"
    start=time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        rows=list(pool.map(lambda row:case(lean,row), HELD))
    assert all(not r["initial"]["accepted"] for r in rows), "initial proposal unexpectedly accepted"
    true=[r for r in rows if r["true"]]
    false=[r for r in rows if not r["true"]]
    def summary(rs):
        return dict(
            count=len(rs),
            generic=sum(r["generic"]["verified"] for r in rs),
            any_repair=sum(any(v["verified"] for v in r["repairs"].values()) for r in rs),
            diag={str(k):sum(r["diagnostic_first_rank"] is not None and r["diagnostic_first_rank"]<=k for r in rs) for k in K},
            syntax={str(k):sum(r["syntax_first_rank"] is not None and r["syntax_first_rank"]<=k for r in rs) for k in K},
            blind_expected={str(k):round(sum(r["blind_expected"][str(k)] for r in rs),6) for k in K},
            routed={family:sum(r["diagnostic_route"] is not None for r in rs if r["family"]==family) for family in sorted({r["family"] for r in rs})},
            replay_accepts=sum(v["verified"] for r in rs for v in r["repairs"].values())+sum(r["generic"]["verified"] for r in rs),
            replay_disagreements=sum(v["accepted"] and not v["verified"] for r in rs for v in list(r["repairs"].values())+[r["generic"]]),
            timeouts=sum(v["code"] is None for r in rs for v in [r["initial"],*r["repairs"].values(),r["generic"]]),
        )
    record=dict(held_sha256=HELD_SHA,rank_sha256=digest(Path(__file__).read_text()),budget=K,
                generic_tactic=GENERIC,repair_tactics=CANDIDATES,
                scopes={"true":"authored core Lean logic/equality/application/rewrite goals",
                        "false":"authored invalid hypotheses to verify nonacceptance"}, 
                true=summary(true),false=summary(false),rows=rows,wall_seconds=round(time.monotonic()-start,6))
    import subprocess
    record["lean_version"]=subprocess.check_output([str(lean),"--version"],text=True).strip()
    output.write_text(json.dumps(record,ensure_ascii=False,indent=2)+"\n")
    print(json.dumps({k:v for k,v in record.items() if k!="rows"},ensure_ascii=False,indent=2))
