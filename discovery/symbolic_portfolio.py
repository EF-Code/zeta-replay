"""Fresh, CPU-only symbolic portfolio with matched outer search budgets.

Uses existing independent replay/audit; no generated Lean code is run here.
This is a local Mathlib tactic portfolio, not the LeanHammer implementation.
"""
from __future__ import annotations
import argparse
import gzip
import json
import os
import re
import time
from pathlib import Path
from discovery import stateful_textbook as sc
from discovery import typed_textbook as tt
from discovery import textbook_transfer as prior

CAP = 64
PER_FAMILY = 4
SALT = 'zeta-symbolic-portfolio-v1'
EXCLUSIONS = ('textbook-stateful','typed-textbook','neural-textbook',
              'learned-policy','frontier-proofs')

def choose(rows, old):
    exclude={row['case'] for row in old}
    canon=lambda row: re.sub(r'\s+', '', row['statement'])
    seen={canon(row) for row in old if 'statement' in row}  # oldest manifest stores only IDs; sc.eligible excludes its source statements
    picked=[]
    for family in prior.FAMILIES:
        candidates=sorted((r for r in rows if r['family']==family
                           and r['cohort']=='fresh' and r['case'] not in exclude),
                          key=lambda r:sc.sha(SALT+':'+r['case']))
        count=0
        for r in candidates:
            key=canon(r)
            if key in seen:
                continue
            seen.add(key)
            picked.append({**r,'cohort':'symbolic-fresh'})
            count+=1
            if count==PER_FAMILY:
                break
    return picked

def frozen(root):
    count=sc.COUNT
    try:
        sc.COUNT=10000
        all_rows=sc.eligible(root)
    finally:
        sc.COUNT=count
    history=[]
    for folder in EXCLUSIONS:
        path=sc.ROOT/'experiments'/folder/'cohort.json.gz'
        history.extend(json.loads(gzip.decompress(path.read_bytes())))
    history.extend(json.loads((sc.ROOT/'experiments/textbook-transfer/cohort.json').read_text()))
    return choose(all_rows,history)

def arms(hints):
    # Fixed local tactic templates. The outer state-expansion cap does not
    # equate the internal search complexity of grind, aesop or solve_by_elim.
    # Both wall time and outer action count are reported.
    hints=list(dict.fromkeys(hints))
    if any(not sc.NAME.fullmatch(h) for h in hints):
        raise ValueError('invalid lemma name')
    baseline=tt.plans([])
    symbolic=[
        ['intros','assumption'],['intros','rfl'],['intros','simp_all'],
        ['intros','omega'],['intros','norm_num'],['intros','ring'],
        ['intros','linarith'],['intros','aesop'],['intros','grind'],
        ['intros','solve_by_elim'],['intros','exact?'],
        ['intros','constructor','all_goals (first | assumption | rfl | simp_all | aesop)'],
        ['intros','ext','all_goals (first | rfl | simp_all | aesop)'],
    ]
    retrieved=[['intros',f'exact {h}'] for h in hints]
    retrieved += [['intros',f'apply {h}','all_goals (first | assumption | rfl | simp_all | solve_by_elim)'] for h in hints]
    retrieved += [['intros',f'simp_all [{h}]'] for h in hints]
    # Shared symbolic closure plans, premise arms differ only in access to
    # names and typed applications, not prelude/toolchain or search cap.
    return {'generic':baseline,
            'symbolic':symbolic,
            'premise_symbolic':retrieved+symbolic,
            'typed_hybrid':tt.plans(hints)+symbolic}

def run(args):
    out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    work=out/'work';work.mkdir(exist_ok=True)
    lean=str(args.lean.resolve())
    if not Path(lean).is_file():
        raise ValueError('provide a pinned Lean executable')
    env=dict(os.environ)
    env['LEAN_PATH']=str(args.modules.resolve())+':'+env.get('LEAN_PATH','')
    cohort=frozen(args.proofnet)
    sc.dump(out/'cohort.json',cohort)
    # Fail rather than quietly lower the predeclared target.
    if len(cohort)!=len(prior.FAMILIES)*PER_FAMILY:
        raise ValueError(f'insufficient fresh cohort: {len(cohort)}')
    screen=[sc.screen_query(r,lean,work,env) for r in cohort]
    sc.dump(out/'screen.json',screen)
    elaborated=[r for r in screen if r['elaboration']=='elaborated']
    start=time.perf_counter()
    rankings,index_rows=sc.rank_index(args.index,elaborated,n=16)
    index_secs=time.perf_counter()-start
    lock=sc.lock(lean,args.proofnet)
    result=dict(status='in_progress',lock=lock,scope='fresh statement selection; not proof-independent pretrained-data claim',
                index_rows=index_rows,index_sha256=sc.sha(args.index.read_bytes()),
                retrieval_seconds=index_secs,
                cap=CAP,search_seconds=sc.SECONDS,replay_seconds=sc.SECONDS,
                frozen=len(cohort),elaborated=len(elaborated),rows=[])
    # Cycle arm order deterministically, reducing systematic cache-order bias.
    for i,row in enumerate(elaborated):
        hints=[x['lemma'] for x in rankings[row['case']]
               if x['lemma'].split('.')[-1]!=row['name']][:4]
        slate=arms(hints)
        names=list(slate)
        order=names[i%len(names):]+names[:i%len(names)]
        scores={}
        for name in order:
            t=time.perf_counter()
            rec=sc.attempt(row,slate[name],2,lean,work,env,CAP)
            rec['wall_seconds']=time.perf_counter()-t
            scores[name]=rec
        result['rows'].append({'case':row['case'],'family':row['family'],
                               'hints':hints,'arm_order':order,'arms':scores})
        sc.dump(out/'results.json',result)
    result['status']='complete'
    sc.dump(out/'results.json',result)

def main():
    p=argparse.ArgumentParser()
    for key in ('lean','modules','proofnet','index','out'):
        p.add_argument('--'+key,required=True,type=Path)
    run(p.parse_args())

if __name__=='__main__':
    main()
