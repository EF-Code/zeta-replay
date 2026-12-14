import argparse, os
from pathlib import Path
from discovery import textbook_width as width, textbook_state_search as search, textbook_transfer as base


def main():
    p=argparse.ArgumentParser(description="Check restart behavior on a core-Lean smoke goal")
    p.add_argument("phase", choices=("first", "resume"))
    p.add_argument("--lean", required=True)
    p.add_argument("--work", required=True, type=Path)
    args=p.parse_args()
    root=search.ROOT
    lean=args.lean
    work=args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    os.environ['ZETA_PREMISE_INDEX']=str(work/'index')
    prelude=search.with_tactics({'prelude':''})['prelude']
    prelude='\n'.join(x for x in prelude.splitlines() if not x.startswith('set_option linter.'))
    prelude+='\n'+(root/'lean/PremiseRank.lean').read_text().split('\n',1)[1]+'\n'
    row=dict(prelude=prelude, statement='(n : Nat) : n + 0 = n')
    goal={'case':'core-smoke','sha256':'00'}
    meta={'goal_sha256':base.digest(row['statement'].encode()),'toolchain':__import__('subprocess').check_output([lean, '--version'], text=True).strip(),'engine':base.digest(prelude.encode())}
    path=work/'checkpoint.json'
    saved=width.restore(path, meta, [goal])
    if args.phase=='first':
      b=base.check(lean,root,prelude+'#zr_build_index "'+os.environ['ZETA_PREMISE_INDEX']+'"\n',False)
      assert b['state']=='elaborated',b
    order=width.balanced_order(goal['sha256'])
    arms=saved.get(goal['case'],{}).get('arms',{})
    for w in order:
      if str(w) in arms:
        print('skip',w,flush=True)
        continue
      if args.phase=='first' and arms:
        # Kill the next live Lean process during its input, before a record can be written.
        import subprocess, time
        pending=work/'Interrupted.lean'
        pending.write_text(base.render(row,f'zr_width_search {w}'))
        child=subprocess.Popen([lean, str(pending)],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL)
        time.sleep(0.02)
        assert child.poll() is None
        child.terminate()
        child.wait()
        print('interrupted',w,flush=True)
        break
      verdict=base.check(lean,root,base.render(row,f'zr_width_search {w}'),True)
      assert verdict['state']=='proved',verdict
      arms[str(w)]=verdict
      width.write_checkpoint(path,{**meta,'cases':{goal['case']:{'order':order,'arms':arms}}})
      print('proved',w,flush=True)


if __name__ == "__main__":
    main()
