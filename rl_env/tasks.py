"""Repository-derived, bounded Lean proof episodes.

This pilot accepts a restricted, declarative tactic grammar only. The verifier
runs in a trusted local process, not an unrestricted agent execution sandbox.
"""
from __future__ import annotations
import dataclasses, hashlib, json, os, re, shutil, subprocess, tempfile
from pathlib import Path

RH_REPO = "https://github.com/leanprover-community/riemann-hypothesis"
RH_REV = "d2b019fd1a88c07003e3c33d0c2e890bf5d7190e"
RH_FILE = "src/New/Determinant/AuxiliaryForms/GridPaths.lean"
RH_NAMES = ("column_self", "column_of_lt", "le_and_le", "squares_append", "squares_row")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IDENT = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
ATOM = rf"(?:{IDENT}(?: \({IDENT} := {IDENT}\))?|\*)"
LIST = rf"\[{ATOM}(?:,\s*{ATOM})*\]"
PATTERN = re.compile(rf"(?:rfl|symm|omega|assumption|exact {IDENT}|(?:rw|simp) {LIST}|induction {IDENT} <;> (?:omega|simp {LIST}))\Z")
MAX_ACTIONS = 8
MAX_ACTION_BYTES = 256

def sha(data: str | bytes) -> str:
    return hashlib.sha256(data.encode() if isinstance(data,str) else data).hexdigest()

@dataclasses.dataclass(frozen=True)
class Task:
    name: str
    qualified: str
    repository: str
    revision: str
    file: str
    source_sha256: str
    prefix: str
    header: str
    closure: str
    oracle: tuple[str,...]
    group: str

    def public(self):
        return {k:getattr(self,k) for k in ("name","qualified","repository","revision","file","source_sha256","group")} | {"statement":self.header,"source_prefix_sha256":sha(self.prefix),"max_actions":MAX_ACTIONS}

def extract_one(source: str, name: str, *, qualifier: str, repository: str, revision: str, file: str, closure: str, group: str) -> Task:
    # Curated declarations only. Fail on different layout; no general Lean
    # parsing or source-span inference from indentation heuristics.
    matches=list(re.finditer(rf"(?m)^(?:lemma|theorem) {re.escape(name)}\b",source))
    if len(matches)!=1:raise ValueError(f"expected one declaration: {name}")
    start=matches[0].start();end=source.index(":= by\n",start)+len(":= by\n")
    body_end=source.find("\n\n",end)
    if body_end<0:body_end=len(source)
    body=source[end:body_end].splitlines()
    if not body or any(not line.startswith("  ") for line in body):
        raise ValueError(f"unsupported proof layout: {name}")
    oracle=tuple(line.strip() for line in body)
    if any(not valid_action(a,name) for a in oracle):raise ValueError(f"unsupported reference action: {name}")
    return Task(name,qualifier+name,repository,revision,file,sha(source),source[:start],source[start:end],closure,oracle,group)

def valid_action(text: str, target: str) -> bool:
    if not isinstance(text,str) or len(text.encode())>MAX_ACTION_BYTES or not PATTERN.fullmatch(text):return False
    # Never pass new Lean commands, comments, strings, arbitrary tactic code,
    # or references to the target declaration through this pilot grammar.
    ids=re.findall(IDENT,text)
    return not any(v.split(".")[-1] in {target,"sorry","admit","sorryAx","native_decide","run_tac","axiom"} for v in ids)

def upstream_tasks(root:Path):
    rev=subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip()
    if rev!=RH_REV:raise ValueError("upstream revision mismatch")
    source=(root/RH_FILE).read_text()
    # Match the Git object exactly; reject local source modifications.
    pinned=subprocess.check_output(["git","show",f"{RH_REV}:{RH_FILE}"],cwd=root)
    if source.encode()!=pinned:raise ValueError("source differs from pinned Git object")
    return [extract_one(source,n,qualifier="New.GridPath.",repository=RH_REPO,revision=RH_REV,file=RH_FILE,
                        closure="end GridPath\nend New\nend\n",group="rh-gridpaths-train-only") for n in RH_NAMES]

def fixture_tasks(root:Path):
    file="tests/Smoke.lean";source=(root/file).read_text()
    return [extract_one(source,n,qualifier="",repository="local-fixture",revision="fixture",file=file,closure="",group="fixture-only")
            for n in ("nonempty_steps","unicode_steps")]

def source_for(task:Task, actions:tuple[str,...]) -> str:
    if len(actions)>MAX_ACTIONS or any(not valid_action(a,task.name) for a in actions):raise ValueError("inadmissible action")
    lines="".join(f"  {a}\n" for a in actions)
    return task.prefix+task.header+lines+"  all_goals trace_state\n"+f"#print axioms {task.qualified}\n"+task.closure

def verify(task:Task, actions:tuple[str,...], command:list[str], cwd:Path, timeout=45, env=None):
    try:src=source_for(task,actions)
    except ValueError:return {"status":"rejected_action","reward":0,"goals":[]}
    # A unique temporary file; the learner's action never edits the header,
    # imported context or verifier. This is a trusted local invocation.
    with tempfile.TemporaryDirectory(prefix="zr-rl-") as tmp:
        p=Path(tmp)/"Episode.lean";p.write_text(src)
        try:run=subprocess.run([*command,"--json",str(p)],cwd=cwd,env=env,capture_output=True,text=True,timeout=timeout)
        except (OSError,subprocess.TimeoutExpired) as exc:return {"status":"infrastructure_or_timeout","reward":None,"detail":type(exc).__name__,"goals":[]}
    messages=[]
    try:messages=[json.loads(line) for line in run.stdout.splitlines() if line.strip()]
    except json.JSONDecodeError:return {"status":"infrastructure_error","reward":None,"goals":[]}
    goals=[m["data"] for m in messages if m.get("kind")=="trace" and m.get("data")]
    errors=[m for m in messages if m.get("severity")=="error"]
    # Anything before the submitted proof's first line is infrastructure or
    # pinned context failure, not a model failure. The header may span lines.
    proof_line=(task.prefix+task.header).count("\n")+1
    context_errors=[m for m in errors if m.get("pos",{}).get("line",0)<proof_line and m.get("kind")!="Tactic.unsolvedGoals"]
    if context_errors or (not messages and run.returncode):
        return {"status":"infrastructure_error","reward":None,"goals":[],"diagnostic":[m.get("data","") for m in context_errors][:3]}
    ax=[m["data"] for m in messages if m.get("severity")=="information" and m.get("data","").startswith(f"'{task.qualified}' ")]
    axioms=None
    if len(ax)==1:
        if ax[0].endswith("does not depend on any axioms"):axioms=[]
        else:
            match=re.fullmatch(r".* depends on axioms: \[([^\]]*)\]",ax[0])
            if match:axioms=[a.strip() for a in match[1].split(",") if a.strip()]
    admitted=any(m.get("kind")=="hasSorry" or "declaration uses 'sorry'" in m.get("data","") for m in messages)
    if run.returncode==0 and not errors and axioms is not None and set(axioms)<=AXIOMS and not admitted:
        return {"status":"solved","reward":1,"goals":[],"axioms":axioms}
    if errors and all(m.get("kind")=="Tactic.unsolvedGoals" for m in errors) and goals:
        return {"status":"open","reward":0,"goals":goals}
    return {"status":"invalid_proof","reward":0,"goals":goals,"diagnostic":[m.get("data","") for m in errors][:3]}

class Episode:
    def __init__(self,task:Task,command:list[str],cwd:Path,env=None):
        self.task=task;self.command=command;self.cwd=cwd;self.env=env;self.actions=();self.attempts=0;self.history=[];self.state=verify(task,(),command,cwd,env=env)
    def observation(self):
        return {"task":self.task.public(),"goals":list(self.state["goals"]),"attempts":self.attempts,"status":self.state["status"],"done":self.state["reward"] in (None,1) or self.attempts>=MAX_ACTIONS}
    def step(self,action,reasoning_summary=None):
        if reasoning_summary is not None and (not isinstance(reasoning_summary,str) or len(reasoning_summary.encode())>4096):raise ValueError("invalid optional reasoning summary")
        if self.state["reward"] in (None,1) or self.attempts>=MAX_ACTIONS:raise ValueError("episode ended")
        before=self.observation();self.attempts+=1
        trial=verify(self.task,self.actions+(action,),self.command,self.cwd,env=self.env)
        if trial["status"] in {"open","solved"}:
            self.actions+=(action,);self.state=trial
        elif trial["reward"] is None:self.state=trial
        self.history.append({"action":action,"reasoning_summary":reasoning_summary,"before":before,"result":trial,"after":self.observation()})
        return trial

def isolated_context(root:Path, lake:str, lean:str, output:Path):
    """Remove the upstream module's compiled artifacts from the search path.

    The returned paths are trusted dependencies, not a filesystem isolation
    boundary against an arbitrary agent. A separate no-network verifier is
    required for an unrestricted Harbor rollout.
    """
    root=root.resolve();output=output.resolve()
    if output.exists():raise ValueError("context output must not exist")
    dst=output/"Lib";dst.mkdir(parents=True)
    source=root/".lake/build/lib/lean/Lib"
    required=("Speed.olean","Speed.olean.private","Speed.olean.server","Speed.ir","Speed.ir.sig","Speed.ilean")
    for name in required:
        shutil.copyfile(source/name,dst/name)
    lake_env=subprocess.check_output([lake,"env","printenv","LEAN_PATH"],cwd=root,text=True,
        env={"PATH":str(Path(lean).parent)+":/usr/bin:/bin","HOME":str(output)}).strip()
    allowed=("Cli","batteries","Qq","aesop","proofwidgets","importGraph","LeanSearchClient","plausible","mathlib")
    package_paths=[str(root/".lake/packages"/p/".lake/build/lib/lean") for p in allowed]
    if not set(package_paths)<=set(lake_env.split(os.pathsep)):raise ValueError("unexpected locked package paths")
    env={"PATH":str(Path(lean).parent)+":/usr/bin:/bin","HOME":str(output),"LEAN_PATH":os.pathsep.join([str(output),*package_paths]),"LC_ALL":"C.UTF-8"}
    # Audit that the target module cannot be imported using this search path.
    with tempfile.TemporaryDirectory(prefix="zr-leak-audit-") as temp:
        f=Path(temp)/"NoTarget.lean"
        f.write_text("import New.Determinant.AuxiliaryForms.GridPaths\n")
        trial=subprocess.run([lean,"--json",str(f)],cwd=output,env=env,capture_output=True,text=True,timeout=45)
        messages=[json.loads(line) for line in trial.stdout.splitlines() if line.strip()]
        if trial.returncode==0 or not any(m.get("severity")=="error" and ("unknown module prefix 'New'" in m.get("data","") or "GridPaths" in m.get("data","")) for m in messages):
            raise ValueError("target module exclusion not verified")
    return env,{"scope":"Lib.Speed plus pinned Mathlib dependencies","target_import_blocked":True,
                "prelude_artifacts":{p.name:sha(p.read_bytes()) for p in sorted(dst.iterdir())}}
