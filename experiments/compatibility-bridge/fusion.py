"""Replay typed, independently checked implications on held external equations."""
import argparse, collections, hashlib, itertools, json, os, pathlib, re, subprocess, time
P=pathlib.Path('.')
LEAN=os.environ.get('LEAN','lean')
EQS=P.joinpath('equations.txt').read_text().splitlines()
SOURCE=P.joinpath('subgraph.lean').read_text()
MAXHB=20000
def digest(x): return hashlib.sha256(str(x).encode()).hexdigest()
def parse(s):
    toks=iter(re.findall(r'[a-z]|[()◇]',s)); tok=next(toks,None)
    def atom():
        nonlocal tok
        if tok=='(':
            tok=next(toks,None); x=expr(); assert tok==')';tok=next(toks,None);return x
        assert tok and tok.isalpha(),(s,tok)
        x=tok;tok=next(toks,None);return x
    def expr():
        nonlocal tok
        x=atom()
        if tok=='◇':
            tok=next(toks,None);x=(x,expr())
        return x
    x=expr();assert tok is None,(s,tok);return x
def equation(i): return tuple(parse(s.strip()) for s in EQS[i-1].split('='))
def vars(t): return {t} if isinstance(t,str) else vars(t[0])|vars(t[1])
def term(t): return t if isinstance(t,str) else f'(op {term(t[0])} {term(t[1])})'
def form(i):
    l,r=equation(i)
    return f'def L{i} {{G : Type}} (op : G → G → G) : Prop := ∀ {" ".join(sorted(vars(l)|vars(r)))} : G, {term(l)} = {term(r)}'
def features(i):
    def walk(t):
        if isinstance(t,str): return ['v']
        a,b=t
        def shape(x): return 'v' if isinstance(x,str) else '('+shape(x[0])+shape(x[1])+')'
        return [shape(t), 'same' if a==b else 'diff']+walk(a)+walk(b)
    l,r=equation(i)
    return collections.Counter(walk(l)+walk(r)+['lhs:'+str(isinstance(l,str)), 'rhs:'+str(isinstance(r,str))])
def distance(i,j):
    a,b=features(i),features(j)
    return sum((a-b).values())+sum((b-a).values())
def extract(kind):
    return sorted(set((int(a),int(b)) for a,b in re.findall(r'^theorem Equation(\d+)_'+kind+r'_Equation(\d+)\b',SOURCE,re.M) if max(int(a),int(b))<=len(EQS)))
pos=extract('implies'); neg=extract('not_implies')
# determine split prior to proof attempts. Reserve all edges into two target families selected by hash.
families=collections.Counter(b for a,b in pos if a!=2)
held_families=sorted((b for b,n in families.items() if n>=2),key=lambda b:digest(('family',b)))[:3]
train=[]; test=[]
for a,b in pos:
    if b in held_families: test.append((a,b,'family-held'))
    elif int(digest(('edge',a,b))[:8],16)%3==0: test.append((a,b,'edge-held'))
    else: train.append((a,b))
# finite controls: exhaustive binary and ternary operation tables, check independent valuations.
def ev(t,env,table,n): return env[t] if isinstance(t,str) else table[n*ev(t[0],env,table,n)+ev(t[1],env,table,n)]
def satisfies(i,table,n):
    l,r=equation(i);v=sorted(vars(l)|vars(r))
    return all(ev(l,dict(zip(v,x)),table,n)==ev(r,dict(zip(v,x)),table,n) for x in itertools.product(range(n),repeat=len(v)))
controls=[]
for a,b in sorted(neg,key=lambda p:digest(('negative',p))):
    found=None
    for n in [2,3]:
        # 3^9=19683; bounded independent enumeration
        for table in itertools.product(range(n),repeat=n*n):
            if satisfies(a,table,n) and not satisfies(b,table,n): found=(n,list(table));break
        if found: break
    if found:
        controls.append({'src':a,'dst':b,'size':found[0],'table':found[1]})
    if len(controls)>=10:break
test += [(c['src'],c['dst'],'negative') for c in controls]
ids=sorted({i for a,b in train for i in [a,b]}|{i for a,b,_ in test for i in [a,b]})
header='import Lean\nset_option warningAsError true\nset_option linter.unusedVariables false\n'+'\n'.join(map(form,ids))+'\n'
def decl(name,a,b,body):
    return f'\nset_option maxHeartbeats {MAXHB} in\ntheorem {name} {{G : Type}} (op : G → G → G) (h : L{a} op) : L{b} op := by\n'+ '\n'.join('  '+l for l in body)+'\n#print axioms '+name+'\n'
def direct(a,b,gen=None):
    return [f'unfold L{a} at h',f'unfold L{b}','intro '+ ' '.join(sorted(vars(equation(b)[0])|vars(equation(b)[1]))),'first | exact h _ _ | exact h _ | exact h _ _ _ | exact h _ _ _ _ | exact h _ _ _ _ _ | exact (h _ _).symm | exact (h _).symm | grind'+(f' (gen := {gen}) (ematch := {gen})' if gen else '')+' only']
def run(name,contents,limit=100):
    file=P/(name+'.lean');file.write_text(contents)
    st=time.monotonic()
    p=subprocess.run([LEAN,str(file)],capture_output=True,text=True,timeout=limit)
    out=p.stdout+p.stderr;P.joinpath(name+'.log').write_text(out)
    accepted=set()
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out):
        ax=set((m.group(2) or '').replace(' ','').split(','))-{''}
        if ax <= {'propext','Classical.choice','Quot.sound'}:accepted.add(m.group(1))
    print(name,'elapsed',round(time.monotonic()-st,2),'rc',p.returncode,'accepted',len(accepted),flush=True)
    return accepted,p.returncode
def bn(a,b):return f'bridge_{a}_{b}'
train_decls={bn(a,b):decl(bn(a,b),a,b,direct(a,b)) for a,b in train}
manifest={'source_revision':'c680a76783d26778c910823416cc40a48df7518d','positive_count':len(pos),'held_target_families':held_families,'train':train,'test':test,'controls':controls,'max_heartbeats_per_attempt':MAXHB,'source_sha256':hashlib.sha256(SOURCE.encode()).hexdigest(),'equations_sha256':hashlib.sha256(P.joinpath('equations.txt').read_bytes()).hexdigest()}
P.joinpath('manifest.json').write_text(json.dumps(manifest,indent=2))
print('split:',len(train),collections.Counter(t[2] for t in test),held_families,flush=True)
good,_=run('train_attempts',header+''.join(train_decls.values()))
bank={(a,b) for a,b in train if bn(a,b) in good}
bank_src=header+''.join(train_decls[bn(a,b)] for a,b in sorted(bank))
verified,rc=run('BridgeBank',bank_src)
assert rc==0 and verified=={bn(a,b) for a,b in bank}
# Exact typed reachability: at most two edges, avoiding repeated nodes.
def paths(a):
    path={}
    q=collections.deque([(a,[])])
    while q:
        cur,edges=q.popleft()
        if len(edges)==2:continue
        for u,v in sorted(bank):
            if u==cur and v!=a and v not in path:
                p=edges+[(u,v)];path[v]=p;q.append((v,p))
    return path
def bridge_body(a,b,chosen,unfiltered=False):
    seq=[];facts=[]
    for j,edge_path in enumerate(chosen):
        prior='h'
        for k,(u,v) in enumerate(edge_path):
            name=f'aux{j}_{k}'
            seq.append(f'have {name} : L{v} op := {bn(u,v)} op {prior}')
            prior=name
        facts.append((prior,edge_path[-1][1]))
        if edge_path[-1][1]==b:return seq+[f'exact {prior}']
    seq += [f'unfold L{i} at {name}' for name,i in facts]+direct(a,b)
    return seq
# All policies get 3 slots; identical original first attempt. Baseline changes search depth.
# Incompatible retrieval evaluates the same bank sorted without source constraints.
# Graph control is an exact path or all same-context reachable bridges.
plans={};policy_slots={};dmap={}
for idx,(a,b,kind) in enumerate(test):
    reachable=paths(a)
    ranks=sorted(reachable,key=lambda v:(distance(v,b),len(reachable[v]),v))
    naive=sorted(bank,key=lambda pair:(distance(pair[1],b),pair))
    top=[reachable[v] for v in ranks[:2]]
    pool=[reachable[v] for v in ranks]
    slots={
        'generic':[direct(a,b),direct(a,b,6),direct(a,b,10)],
        'unfiltered':[direct(a,b)]+[bridge_body(a,b,[[p]]) for p in naive[:2]],
        'compatible':[direct(a,b)]+[bridge_body(a,b,[p]) for p in top],
        'graph_all':[direct(a,b),bridge_body(a,b,[reachable[b]]) if b in reachable else bridge_body(a,b,pool),direct(a,b,10)],
        'fusion':[direct(a,b),bridge_body(a,b,top[:1]),bridge_body(a,b,top)],
    }
    for mode,ss in slots.items():
        ss=list(dict.fromkeys(tuple(b) for b in ss))
        names=[]
        for j,body in enumerate(ss):
            key=(idx,tuple(body))
            if key not in plans:
                name=f'test_{idx}_{len(plans)}'
                plans[key]=name;dmap[name]=decl(name,a,b,body)
            names.append(plans[key])
        policy_slots[(idx,mode)]=names
# Batch independent declarations, no global theorem attributes. All bridging facts explicitly applied.
# Split into batches to bound run time. Axioms are checked on success.
acc=set()
for k in range(0,len(dmap),40):
    names=list(dmap)[k:k+40]
    ok,_=run(f'eval_{k//40}',bank_src+''.join(dmap[n] for n in names),limit=120)
    acc.update(set(names)&ok)
summary={}
used=set()
rows=[]
for idx,(a,b,kind) in enumerate(test):
    row={'src':a,'dst':b,'cohort':kind,'results':{}}
    for mode in slots:
        ns=policy_slots[(idx,mode)]
        first=next((k+1 for k,n in enumerate(ns) if n in acc),None)
        if first:used.add(ns[first-1])
        key=(kind,mode); v=summary.setdefault(key,{'n':0,'solved':0,'attempts':0});v['n']+=1;v['solved']+=bool(first);v['attempts']+=first or len(ns)
        row['results'][mode]={'first_success_slot':first,'attempts':ns}
    rows.append(row)
ok,rc=run('Certificates',bank_src+''.join(dmap[n] for n in sorted(used)),limit=100)
assert rc==0 and used<=ok
assert not any(r['cohort']=='negative' and any(v['first_success_slot'] for v in r['results'].values()) for r in rows)
# Independently decide finite controls on concrete Fin n operation tables.
cs='import Lean\nset_option warningAsError true\nset_option linter.unusedVariables false\n'+ '\n'.join(map(form,ids))+'\n'
for i,c in enumerate(controls):
    n=c['size'];ts=', '.join(map(str,c['table']))
    cs+=f'def op{i} (a b : Fin {n}) : Fin {n} := (#[{ts}] : Array (Fin {n}))[(a.val * {n} + b.val)]!\n'
    a,b=c['src'],c['dst'];cs+=f'theorem negative_{i} : L{a} op{i} ∧ ¬ L{b} op{i} := by\n  unfold L{a} L{b}\n  decide\n#print axioms negative_{i}\n'
ok,rc=run('Countermodels',cs);assert rc==0 and len(ok)==len(controls)
results={'train_attempts':len(train),'verified_bank':sorted(bank),'unique_eval_attempts':len(dmap),'certificates':len(used),'rows':rows,'summary':{f'{k[0]}:{k[1]}':v for k,v in summary.items()}}
P.joinpath('results.json').write_text(json.dumps(results,indent=2))
print(json.dumps(results['summary'],indent=2),flush=True)
