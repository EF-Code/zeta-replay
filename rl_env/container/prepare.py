"""Materialize a minimal offline image input from a verified local source build."""
from __future__ import annotations
import argparse,hashlib,json,os,shutil,subprocess
from pathlib import Path
from rl_env.tasks import RH_REV
ALLOWED_PACKAGES=("Cli","batteries","Qq","aesop","proofwidgets","importGraph","LeanSearchClient","plausible","mathlib")
MANIFEST_HASH="1ca30c6dbe09b87480442ac14f68f6fcb12b0365972f930ca0ca41c91c4a376c"
EXT=(".olean",".olean.private",".olean.server",".ir",".ir.sig",".ilean")
def digest(p:Path):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def stage_file(s:Path,d:Path):
    # Hard links only for immutable build inputs; copy fallback across mounts.
    if s.is_symlink() or not s.is_file():raise ValueError(f"not regular file: {s.name}")
    d.parent.mkdir(parents=True,exist_ok=True)
    try:os.link(s,d)
    except OSError:shutil.copyfile(s,d);shutil.copymode(s,d)
def stage_tree(s:Path,d:Path,*,extra=()):
    if not s.is_dir():raise ValueError(f"missing directory: {s.name}")
    for p in sorted(s.rglob("*")):
        if p.is_file() and p.name.endswith(EXT+extra):
            stage_file(p,d/p.relative_to(s))
def prepare(root:Path,toolchain:Path,out:Path):
    root=root.resolve();toolchain=toolchain.resolve();out=out.resolve()
    if out.exists():raise ValueError("build context must not exist")
    if subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip()!=RH_REV:raise ValueError("source revision mismatch")
    if digest(root/"lake-manifest.json")!=MANIFEST_HASH:raise ValueError("dependency manifest mismatch")
    lean=toolchain/"bin/lean"
    ver=subprocess.check_output([str(lean),"--version"],text=True).strip()
    if "4.37.0-rc1" not in ver or "0b77e12952ad39077d80d8bd6b66d601f225c321" not in ver:raise ValueError("toolchain mismatch")
    packages={x["name"].strip("«»"):x["rev"] for x in json.loads((root/"lake-manifest.json").read_text())["packages"]}
    out.mkdir();stage_file(lean,out/"lean/bin/lean")
    stage_tree(toolchain/"lib/lean",out/"lean/lib/lean",extra=(".so",))
    prelude=out/"context/prelude/Lib"
    source=root/".lake/build/lib/lean/Lib"
    for ext in EXT:stage_file(source/("Speed"+ext),prelude/("Speed"+ext))
    empty_package_paths=[]
    for name in ALLOWED_PACKAGES:
        pkg=root/".lake/packages"/name
        rev=subprocess.check_output(["git","rev-parse","HEAD"],cwd=pkg,text=True).strip()
        if rev!=packages[name]:raise ValueError(f"dependency revision mismatch {name}")
        built=pkg/".lake/build/lib/lean";target=out/"context/packages"/name
        if built.is_dir():stage_tree(built,target,extra=(".so",))
        else:target.mkdir(parents=True);empty_package_paths.append(name)
    # Public notices accompany the compiled prelude and dependency context.
    for name in ("LICENSE","NOTICE","ATTRIBUTION.md"):
        if (root/name).is_file():stage_file(root/name,out/"context/notices/rh"/name)
    for name in ALLOWED_PACKAGES:
        for filename in ("LICENSE","LICENSE.txt","NOTICE"):
            p=root/".lake/packages"/name/filename
            if p.is_file() and not p.is_symlink():stage_file(p,out/"context/notices"/name/filename)
    for name in ("LICENSE","LICENSES","NOTICE"):
        if (toolchain/name).is_file() and not (toolchain/name).is_symlink():stage_file(toolchain/name,out/"lean"/name)
    licenses=toolchain/"LICENSES"
    if licenses.is_dir():
        for l in licenses.rglob("*"):
            if l.is_file() and not l.is_symlink():stage_file(l,out/"lean/LICENSES"/l.relative_to(licenses))
    paths=["/opt/zr-context/prelude",*[f"/opt/zr-context/packages/{p}" for p in ALLOWED_PACKAGES]]
    (out/"context/lean-path.txt").write_text(":".join(paths)+"\n")
    shutil.copyfile(Path(__file__).with_name("Dockerfile"),out/"Dockerfile")
    files=[p for p in out.rglob("*") if p.is_file()]
    if any(".git" in p.relative_to(out).parts or "GridPaths" in p.name or p.suffix==".lean" for p in files):raise ValueError("unexpected source or target artifacts")
    # Compute a deterministic digest of exact runtime payload, not an image ID.
    all_hash=hashlib.sha256();size=0
    for p in sorted(files):
        size+=p.stat().st_size
        all_hash.update(str(p.relative_to(out)).encode()+b"\0"+digest(p).encode()+b"\n")
    return {"source_commit":RH_REV,"manifest_sha256":MANIFEST_HASH,"lean_version":ver,"packages":{name:packages[name] for name in ALLOWED_PACKAGES},
            "empty_package_paths":empty_package_paths,"files":len(files),"bytes":size,"context_sha256":all_hash.hexdigest(),"contains_target_source_or_module":False}
def main():
    p=argparse.ArgumentParser();p.add_argument("--upstream",type=Path,required=True);p.add_argument("--toolchain",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args()
    result=prepare(a.upstream,a.toolchain,a.out);print(json.dumps(result,indent=2))
if __name__=="__main__":main()
