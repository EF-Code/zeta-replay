"""Rebuild standalone Lean certificate bundles from archived mechanism runs."""
from __future__ import annotations
import argparse,gzip,json,re,subprocess
from pathlib import Path
from discovery.mechanism_library import ROOT,HOLDOUT,invoke,audited
from discovery.mechanism_compose import SOURCE
DIR=ROOT/"experiments/mechanism-library"

def load(name):
    p=DIR/name
    return json.loads(gzip.decompress(p.read_bytes()) if p.suffix==".gz" else p.read_text())

def proof_decl(name,stmt,tactic):
    return f"theorem {name} {stmt} := by\n"+"\n".join("  "+l for l in tactic.splitlines())+f"\n#print axioms {name}\n"

def build():
    h=json.loads(HOLDOUT.read_text())
    r=load("results.json.gz")
    parts=["import Lean\nset_option maxHeartbeats 150000\nset_option linter.unusedSimpArgs false\n"];names=[]
    for family,data in h["families"].items():
        ns="ZR_"+family
        parts.extend([f"namespace {ns}",data["prelude"]])
        for row in r["rows"]:
            if row["family"]!=family or not row["truth"]:continue
            assert row["statement"]==next(x[1] for x in data["cases"] if x[0]==row["name"])
            winner=row["arms"]["library"];assert winner["proved"]
            last=winner["attempts"][-1];assert last["state"]=="proved"
            name="cert_"+row["name"]
            prefix=last["prefix"].replace("zr_aux","aux_"+row["name"])
            if prefix:parts.append(prefix)
            parts.append(proof_decl(name,row["statement"],last["proof"].replace("zr_aux","aux_"+row["name"])))
            names.append(ns+"."+name)
        cert=r["negative_certificates"][family]
        assert cert["proved"]
        name="refutation";parts.append(proof_decl(name,": "+h["refutations"][family],cert["attempts"][-1]["proof"]))
        names.append(ns+"."+name);parts.append(f"end {ns}\n")
    # At the end, audit qualified names instead of relying on namespace-local printing.
    parts.extend("#print axioms "+n for n in names)
    (DIR/"MacroCertificates.lean").write_text("\n".join(parts)+"\n")
    q=load("compose-results.json.gz")
    context=SOURCE.read_text().split("\ntheorem composition_warmup_62",1)[0]
    parts=[context,"set_option maxRecDepth 8192","set_option maxHeartbeats 150000"];qn=[]
    for row in q["rows"]:
        cert=row.get("finite_certificate")
        if not cert or not cert["proved"]:continue
        stem=row["id"].replace("-","_")
        a=cert["attempts"][-1]
        src=a["source"];stmt=src.split("theorem zr_target ",1)[1].split(" := by",1)[0]
        finite="finite_"+stem
        parts.append(proof_decl(finite,stmt,a["proof"]));qn.append(finite)
        if not row["present"]:
            assert row["arms"]["recursive"]["proved"]
            a=row["arms"]["recursive"]["attempts"][-1]
            name="cert_"+stem;parts.append(proof_decl(name,row["statement"],a["proof"]));qn.append(name)
    (DIR/"ComposeCertificates.lean").write_text("\n".join(parts)+"\n")
    return names,qn

def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",required=True);a=p.parse_args()
    lean=str(Path(a.lean).resolve());names,compose=build()
    for file,ns in (("MacroCertificates.lean",names),("ComposeCertificates.lean",compose)):
        proc=subprocess.run([lean,"--json",str(DIR/file)],capture_output=True,text=True,timeout=120)
        output="\n".join(json.loads(l).get("data","") for l in proc.stdout.splitlines() if l.startswith("{"))
        rec={"state":"compiled" if proc.returncode==0 else "rejected","output":output}
        if not all(audited(rec,n) for n in ns):
            raise RuntimeError((file,output,proc.stderr))
        print(file,len(ns),"axiom checks passed")
if __name__=="__main__":main()
