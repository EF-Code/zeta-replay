"""Two-stage premise retrieval: shared broad pool, exact Lean-state probes,
matched narrow slate, fresh external textbook problems.
"""
from __future__ import annotations
import argparse,collections,concurrent.futures,heapq,json,math,os,re,tempfile,time,gzip
from pathlib import Path
from discovery import stateful_textbook as sc
from discovery import textbook_transfer as prior
from discovery.calibrate_retrieval import words
from discovery.stateful_textbook import attempt,run_lean,screen_query,sha,dump,NAME,ROOT

SALT="zeta-typed-textbook-v1"
PER_FAMILY=2
PER_LANE=16
WIDTH=4
CAP=64
PROBE_SECONDS=45

def frozen(root):
    # Reuse the exact previous statement-only source parser, but enumerate
    # the supported corpus and exclude BOTH earlier experimental cohorts.
    n=sc.COUNT
    try:
        sc.COUNT=10000
        all_rows=sc.eligible(root)
    finally:sc.COUNT=n
    prev=ROOT/"experiments/textbook-stateful/cohort.json.gz"
    earlier=json.loads(gzip.decompress(prev.read_bytes()))
    excluded={r["case"] for r in earlier}
    statements={re.sub(r"\s+","",r["statement"]) for r in earlier}
    out=[]
    for family in prior.FAMILIES:
        eligible=sorted((r for r in all_rows if r["cohort"]=="fresh" and r["family"]==family and r["case"] not in excluded),key=lambda r:sha(SALT+":"+r["case"]))
        for r in eligible:
            k=re.sub(r"\s+","",r["statement"])
            if k in statements:continue
            statements.add(k);out.append({**r,"cohort":"typed-fresh"})
            if sum(x["family"]==family for x in out)==PER_FAMILY:break
    return out

def broad_pool(index,rows,per_lane=PER_LANE):
    queries={r["case"]:(set(r["query"]["whole"]),set(r["query"]["conclusion"]),words(" ".join(r["query"]["whole"]))) for r in rows}
    relevant=set().union(*(a|b for a,b,_ in queries.values())) if queries else set()
    df=collections.Counter();total=0
    with index.open() as f:
        for l in f:
            t=json.loads(l);df.update(set(t["conclusion"])&relevant);total+=1
    idf={x:math.log((total+1)/(df[x]+1)) for x in relevant}
    heaps={k:[[],[],[]] for k in queries}
    with index.open() as f:
        for l in f:
            t=json.loads(l);n=t["name"]
            if not NAME.fullmatch(n) or n.startswith("_") or "._" in n or n.endswith(".recOn"):continue
            c=set(t["conclusion"]);w=set(t["whole"]);nw=words(n)
            for k,(q,qc,qw) in queries.items():
                # Diverse lanes: direct conclusion, whole-type hybrid, and
                # name-to-goal tokens (hypotheses included).
                if not (c&qc or w&q or nw&qw):continue
                base=sum(idf[x] for x in c&qc)+0.22*sum(idf[x] for x in w&q)-0.16*len(c-qc)
                whole=sum(idf[x] for x in w&q)+0.4*sum(idf[x] for x in c&qc)-0.25*len(w-q)
                lexical=2.5*len(nw&qw)/(1+0.2*len(nw-qw))
                scores=(base,whole+lexical,lexical+0.12*whole)
                for heap,score in zip(heaps[k],scores):
                    item=(round(score,8),n)
                    if len(heap)<per_lane:heapq.heappush(heap,item)
                    elif item>heap[0]:heapq.heapreplace(heap,item)
    pools={}
    for k,lanes in heaps.items():
        rankings=[[name for score,name in sorted(h,reverse=True)] for h in lanes]
        fusion=collections.defaultdict(float)
        for lane in rankings:
            for i,name in enumerate(lane):fusion[name]+=1/(10+i+1)
        pool=sorted(fusion,key=lambda n:(-fusion[n],n))
        pools[k]={"pool":pool,"lanes":rankings,"fusion":dict(fusion)}
    return pools,total

def probe_src(row,names,split,path):
    assert all(NAME.fullmatch(x) for x in names)
    arr="#["+", ".join(json.dumps(x,ensure_ascii=False) for x in names)+"]"
    return ("import TypedPremises\n"+row["prelude"]+"\nset_option maxHeartbeats 200000\nset_option maxRecDepth 4096\n"
        +"open Lean Elab Tactic\nelab \"zr_rank_trial\" : tactic => ZetaTypedPremises.run "
        +arr+" "+("true" if split else "false")+" "+json.dumps(str(path))+"\n"
        +f"example {row['statement']} := by\n  zr_rank_trial\n")

def probe(row,names,split,lean,work,env):
    with tempfile.TemporaryDirectory(dir=work) as d:
        p=Path(d)/"rank.json"
        run=run_lean(lean,work,env,probe_src(row,names,split,p),PROBE_SECONDS)
        if not p.exists():return {"status":run["state"],"rows":[],"seconds":run["seconds"],"diagnostic":run["output"][:800]}
        data=json.loads(p.read_text());data["seconds"]=run["seconds"];return data

def rerank(pool,root,split):
    """One comparison per candidate, no reference proof information.

    Direct or forward closure wins; then progressing application with
    remaining obligations; then useful derived fact. Retain coarse ordering
    as deterministic tie-break. Never treat a probe as certified.
    """
    order={n:i for i,n in enumerate(pool)}
    direct={};by_goal=collections.defaultdict(dict)
    for r in root.get("rows",[]):
        p=r["probe"];n=p["name"]
        if not p["applicable"]:continue
        if p["remaining"]==0:score=(0,0,0,order[n])
        elif p["mode"]=="apply" and p["progress"]:score=(1,p["remaining"],p["residual_size"],order[n])
        elif p["mode"]=="forward" and p["overlap"]>0:score=(2,-p["overlap"],0,order[n])
        else:score=(3,p["remaining"],0,order[n])
        direct[n]=min(score,direct.get(n,score))
    for r in split.get("rows",[]):
        p=r["probe"];n=p["name"];g=r["goal"]
        if p["applicable"] and p["remaining"]==0:
            by_goal[g][n]=order[n]
            # Closed branch earns priority (below closed whole target).
            score=(1,0,0,order[n]);direct[n]=min(score,direct.get(n,score))
    ranked=sorted(pool,key=lambda n:direct.get(n,(4,0,0,order[n])))
    return ranked,{str(k):sorted(v,key=v.get) for k,v in by_goal.items()}

def plans(names):
    # IDENTICAL policy for each narrow shortlist; difference only ranking.
    # Put cheap direct apply/forward candidates before expensive closures.
    intro=["intros"]
    q=[intro+["assumption"],intro+["rfl"],intro+["simp_all"],intro+["omega"]]
    for h in names:
        if not NAME.fullmatch(h):raise ValueError("invalid lemma")
        q.extend([
             intro+[f"apply {h}","all_goals (first | assumption | rfl | solve_by_elim | omega)"],
             intro+[f"zr_forward {h}","first | assumption | rfl | solve_by_elim"],
             intro+[f"rw [{h}]","all_goals (first | assumption | rfl | simp_all | omega)"],
             intro+[f"rw [← {h}]","all_goals (first | assumption | rfl | simp_all | omega)"],
             intro+[f"simp_all [{h}]"],
        ])
    if names:
        choices=" | ".join(f"(apply {h}; all_goals (first | assumption | rfl | solve_by_elim); done)" for h in names)
        q += [intro+["constructor",f"all_goals (first | assumption | rfl | {choices})"]]
    q += [intro+["constructor","all_goals (intros; first | assumption | solve_by_elim | omega)"],intro+["ext","all_goals simp_all"],intro+["solve_by_elim"],intro+["exact?"],intro+["grind"]]
    return q

def run(a):
    a.out.mkdir(exist_ok=True,parents=True);work=a.out/"work";work.mkdir(exist_ok=True)
    env=os.environ.copy();env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","")
    lean=str(a.lean.resolve())
    cohort=frozen(a.proofnet)
    dump(a.out/"cohort.json",cohort);print("FROZEN",len(cohort),sha((a.out/"cohort.json").read_bytes()),flush=True)
    if a.prepared:
        if json.loads((a.prepared/"cohort.json").read_text())!=cohort:raise ValueError("prepared cohort drift")
        screened=json.loads((a.prepared/"screen.json").read_text())
        for original,saved in zip(cohort,screened):
            if any(saved[k]!=v for k,v in original.items()):raise ValueError("prepared query drift")
        prepared=json.loads((a.prepared/"pools.json").read_text())
        if prepared["index_sha256"]!=sha(a.index.read_bytes()):raise ValueError("prepared index drift")
        pools,total=prepared["pools"],prepared["index_count"]
    else:
        with concurrent.futures.ThreadPoolExecutor(a.workers) as ex:
            screened=list(ex.map(lambda r:screen_query(r,lean,work,env),cohort))
        pools,total=broad_pool(a.index,[r for r in screened if r["elaboration"]=="elaborated"],a.per_lane)
    dump(a.out/"screen.json",screened)
    usable=[r for r in screened if r["elaboration"]=="elaborated"]
    print("SCREEN",collections.Counter(r["elaboration"] for r in screened),flush=True)
    dump(a.out/"pools.json",{"index_count":total,"index_sha256":sha(a.index.read_bytes()),"pools":pools})
    print("BROAD",total,{k:len(v["pool"]) for k,v in pools.items()},flush=True)
    def eval_case(row):
        pool=pools[row["case"]]["pool"]
        root=probe(row,pool,False,lean,work,env)
        outer=row["query"]["conclusion"][0] if row["query"]["conclusion"] else ""
        split=probe(row,pool,True,lean,work,env) if outer in ("And","Iff") else {"status":"not_applicable","rows":[]}
        ranked,branches=rerank(pool,root,split)
        coarse=pool[:a.width];typed=ranked[:a.width]
        arms={}
        # Two retrieval policies share the candidate pool and execution cap;
        # generic reports the no-extra-premise control.
        for k,h in (("generic",[]),("coarse",coarse),("typed",typed)):
            arms[k]=attempt(row,plans(h),2,lean,work,env,a.cap)
        print(row["case"],"coarse",coarse,"typed",typed,"root",root["status"],"split",split["status"],{k:(v["proved"],v["stats"] and v["stats"]["actions"]) for k,v in arms.items()},flush=True)
        return {**row,"coarse":coarse,"typed":typed,"ranked":ranked,"branches":branches,"root_probe":root,"split_probe":split,"arms":arms}
    records=[]
    with concurrent.futures.ThreadPoolExecutor(a.workers) as ex:
        for row in ex.map(eval_case,usable):
            records.append(row)
            dump(a.out/"results.json",{"rows":records,"cohort_sha256":sha((a.out/"cohort.json").read_bytes()),"width":a.width,"cap":a.cap,"per_lane":a.per_lane,"toolchain":sc.lock(lean,a.proofnet),"probe_source_sha256":sha((ROOT/"discovery/TypedPremises.lean").read_bytes()),"driver_sha256":sha(Path(__file__).read_bytes())})
    for k in ("generic","coarse","typed"):print(k,sum(r["arms"][k]["proved"] for r in records),"/",len(records),flush=True)

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--proofnet",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--index",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--workers",type=int,default=4);p.add_argument("--width",type=int,default=WIDTH);p.add_argument("--per-lane",type=int,default=PER_LANE);p.add_argument("--cap",type=int,default=CAP);p.add_argument("--prepared",type=Path)
    a=p.parse_args();a.out=a.out.resolve();run(a)
if __name__=="__main__":main()
