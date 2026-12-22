"""Audit an explicit dependency DAG, not an automatic blueprint generator.

Verify each exact theorem with only its declared ancestors, then independently
replay the graph. The caller supplies reviewed statements.
"""
import argparse,json,os,re
from pathlib import Path
from discovery import frontier_proof as fp,stateful_textbook as sc
IDENT=re.compile(r"zr_[A-Za-z0-9_]+\Z")

def order(nodes):
    by={n["name"]:n for n in nodes}
    if len(by)!=len(nodes) or any(not IDENT.fullmatch(k) for k in by):raise ValueError("invalid node names")
    done=set();active=set();out=[]
    def visit(k):
        if k in active:raise ValueError("cycle")
        if k in done:return
        if k not in by:raise ValueError("unknown dependency")
        active.add(k)
        for p in by[k]["parents"]:visit(p)
        active.remove(k);done.add(k);out.append(by[k])
    for k in by:visit(k)
    return out

def declaration(node,rename=None):
    proof=node["proof"]
    if not proof.strip() or fp.FORBIDDEN.search(proof):raise ValueError("prohibited tactic text")
    return "theorem "+(rename or node["name"])+" "+node["statement"]+" := by\n"+"\n".join("  "+s for s in proof.splitlines())+"\n"

def verify(nodes,target,prelude,lean,work,env):
    sorted_nodes=order(nodes)
    by={n["name"]:n for n in sorted_nodes}
    if target not in by:raise ValueError("unknown target")
    def ancestors(k):
        result=set()
        for p in by[k]["parents"]:result|={p}|ancestors(p)
        return result
    records=[]
    for n in sorted_nodes:
        deps=ancestors(n["name"])
        body=prelude+"\nset_option maxHeartbeats 200000\nset_option maxRecDepth 4096\n"
        body+="".join(declaration(p) for p in sorted_nodes if p["name"] in deps)
        body+=declaration(n,"zr_textbook_test")+"#print axioms zr_textbook_test\n"
        r=sc.run_lean(lean,work,env,body,timeout=40)
        records.append({"name":n["name"],"accepted":sc.audit(r),"ancestors":sorted(deps),"report":r["output"][-1200:]})
        if not records[-1]["accepted"]:return {"verified":False,"nodes":records}
    body=prelude+"\nset_option maxHeartbeats 200000\nset_option maxRecDepth 4096\n"
    body+="".join(declaration(n) for n in sorted_nodes if n["name"] in ancestors(target))
    body+=declaration(by[target],"zr_textbook_test")+"#print axioms zr_textbook_test\n"
    r=sc.run_lean(lean,work,env,body,timeout=40)
    return {"verified":sc.audit(r),"nodes":records,"report":r["output"][-1200:],"source":body if sc.audit(r) else None}

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--out",type=Path,required=True);p.add_argument("--canary",type=Path,required=True);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    src=json.loads(a.canary.read_text());assert src["verification"]["verified"]
    # Manually lift the actual generated proof into two named nodes.
    if src["proof"]!="have h : n + 0 = n := by\n  rfl\nexact h":raise ValueError("unexpected canary proof")
    nodes=[{"name":"zr_aux","statement":"(n : Nat) : n + 0 = n","parents":[],"proof":"rfl"},
           {"name":"zr_final","statement":"(n : Nat) : n + 0 = n","parents":["zr_aux"],"proof":"exact zr_aux n"}]
    env=dict(os.environ);lean=str(a.lean.resolve())
    result=verify(nodes,"zr_final","import Lean",lean,a.out,env)
    false=[{**nodes[0],"statement":"(n : Nat) : n + 0 = n + 1"},nodes[1]]
    bad=verify(false,"zr_final","import Lean",lean,a.out,env)
    assert result["verified"] and not bad["verified"]
    sc.dump(a.out/"blueprint.json",{"nodes":nodes,"verified":result,"false_control":bad,"provenance":"manual lifting of a 4B generated verified canary; not autonomous blueprint generation"})
if __name__=="__main__":main()
