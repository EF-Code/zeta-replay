"""Build the private Colab pilot from a locally verified table."""
import argparse, base64, gzip, hashlib, json
from pathlib import Path
from rl_env.colab_policy import check_table

def main():
    p=argparse.ArgumentParser();p.add_argument("table",type=Path);p.add_argument("output",type=Path);a=p.parse_args()
    raw=a.table.read_bytes()
    check_table(json.loads(raw))
    root=Path(__file__).resolve().parents[1]
    code=(root/"rl_env/colab_policy.py").read_text()
    digest=hashlib.sha256(raw).hexdigest()
    packed=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
    def md(s):return {"cell_type":"markdown","metadata":{},"source":s.splitlines(keepends=True)}
    def cell(s):return {"cell_type":"code","metadata":{},"source":s.splitlines(keepends=True),"execution_count":None,"outputs":[]}
    cells=[md("# ZetaReplay: Lean-verified finite replay RL pilot\n\n20 pinned GridPaths reconstruction episodes, 42 replay states. Reinforcement learning over certified action choices with terminal Lean reward, not arbitrary tactic generation. All tasks are training-only. Frozen and trained policy are compared on the same randomized action-order controls; no transfer claims. The public source is [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e), with upstream license and attribution retained. No hidden reasoning traces.\n\nSelect a free GPU runtime; 40 bounded episodes. No paid runtime or API key required."),
    cell("import subprocess,sys,torch\nprint('Torch:',torch.__version__)\nassert torch.cuda.is_available(), 'Choose a GPU runtime (T4 is sufficient)'\nprint(torch.cuda.get_device_name(0))\nsubprocess.run([sys.executable,'-m','pip','install','-q','transformers==4.57.3','peft==0.18.0','accelerate>=1.6,<2'],check=True)\n"),
    cell("from google.colab import drive\nfrom pathlib import Path\nif not Path('/content/drive/MyDrive').is_dir(): drive.mount('/content/drive')\nassert Path('/content/drive/MyDrive').is_dir(), 'Mount Drive before running; it will retain the adapter and audit report.'\n"),
    cell("import gzip,base64,hashlib,json\nraw=gzip.decompress(base64.b64decode("+repr(packed)+"))\nassert hashlib.sha256(raw).hexdigest()=="+repr(digest)+"\ntable=json.loads(raw)\nprint('Verified transition counts:',table['counts'])\n"),
    cell(code),
    cell("from datetime import datetime, timezone\nout=Path('/content/drive/MyDrive/ZetaReplay/experiments/finite-replay-rl')/datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')\nout.parent.mkdir(parents=True,exist_ok=True)\nreport=run(table,out,episodes=40,seed=42)\nprint('Saved report & adapter:',out)\n")]
    # Include upstream documents for the derived proof data, without copying
    # the complete source or compiled target into the notebook.
    r=a.table.parent/"rh"
    for name in ("LICENSE","NOTICE","ATTRIBUTION.md"):
        path=r/name
        if path.is_file():cells.append(md("## Upstream "+name+"\n\n"+path.read_text()))
    notebook={"cells":cells,"metadata":{"accelerator":"GPU","colab":{"provenance":[],"gpuType":"T4"},"kernelspec":{"display_name":"Python 3","language":"python","name":"python3"}},"nbformat":4,"nbformat_minor":0}
    a.output.write_text(json.dumps(notebook,ensure_ascii=False,indent=1)+"\n")
    print(a.output,digest)
if __name__=="__main__":main()
