"""Source/target-disjoint transfer of learned verified bridge utility."""
from laws import *
import concurrent.futures, functools, math
VAMPIRE=os.getenv("VAMPIRE","vampire")
REV="c680a76783d26778c910823416cc40a48df7518d"
assert hashlib.sha256(P.joinpath('equations.txt').read_bytes()).hexdigest()=='e30e1a6735011ff36fdb228d37b232eb7cda9d4a836cbbefc69c07e6871c8010'

prev=json.load(open('manifest.json'));pres=json.load(open('results.json'))
used={i for a,b,*_ in prev['train']+prev['test'] for i in (a,b)}
dev=sorted(set((a,b) for a,b,*_ in prev['train']+prev['test'] if a!=2 and (a,b) not in {(x['src'],x['dst']) for x in prev['controls']}))
pop=collections.Counter(b for a,b in pres['verified_bank'])
vocab=sorted(pop,key=lambda x:(-pop[x],x))[:10]
# Source and target IDs never seen in previous experiment. Select by hash before any search.
audit=json.load(open('austin_frozen.json'))
used.update(i for a,b in audit['test'] for i in (a,b))
files=[P/'generated'/f'Proofs{i}.lean' for i in (1,2,3)]
source_hashes={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
labels={}
for file in files:
    for a,b in re.findall(r'^theorem Equation(\d+)_implies_Equation(\d+)\b',file.read_text(),re.M):
        a,b=int(a),int(b)
        if max(a,b)<=len(EQS) and a not in used and b not in used:
            labels[(a,b)]=str(file)
raw=sorted(labels)
groups=collections.defaultdict(list)
for a,b in raw:groups[a].append(b)
sources=sorted((a for a,bs in groups.items() if len(bs)>=3),key=lambda a:digest(('proven-cross-sources-v1',a)))[:16]
test=[(a,b) for a in sources for b in sorted(groups[a],key=lambda b:digest(('proven-cross-target-v1',a,b)))[:3]]
# Independent negative controls: select random disjoint implications on the same sources
# and require explicit binary countermodels. No search outputs consulted.
def ev(t,env,table,n):return env[t] if isinstance(t,str) else table[n*ev(t[0],env,table,n)+ev(t[1],env,table,n)]
def sat(i,table,n):
    l,r=equation(i);v=sorted(vars(l)|vars(r))
    return all(ev(l,dict(zip(v,x)),table,n)==ev(r,dict(zip(v,x)),table,n) for x in itertools.product(range(n),repeat=len(v)))
tables=list(itertools.product(range(2),repeat=4))
neg=[]
for a in sources:
    ts=[t for t in tables if sat(a,t,2)]
    if not ts:continue
    for b in sorted((b for b in range(1,len(EQS)+1) if b not in used and b!=a and (a,b) not in raw),key=lambda b:digest(('neg-v1',a,b)))[:200]:
        t=next((t for t in ts if not sat(b,t,2)),None)
        if t is not None:neg.append((a,b,tuple(t)));break
    if len(neg)>=10:break
assert len(test)==48 and len(set(test))==48
assert not any(a in used or b in used for a,b in test)
ids=sorted({i for a,b in dev+test+[(a,b) for a,b,_ in neg] for i in (a,b)}|set(vocab))
header='import Lean\nset_option warningAsError true\nset_option linter.unusedVariables false\n'+'\n'.join(map(form,ids))+'\n'
def name(tag,a,b,c=None):return f'{tag}_{a}_{b}'+(f'_{c}' if c is not None else '')
def decl(n,a,b,steps,hb=20000):
    return f'\nset_option maxHeartbeats {hb} in\ntheorem {n} {{G : Type}} (op : G → G → G) (h : L{a} op) : L{b} op := by\n'+'\n'.join('  '+l for l in steps)+f'\n#print axioms {n}\n'
def tactic(gen=None,em=None):
    exact=['exact h '+' '.join(['_']*i) for i in range(1,6)]
    exact += ['exact (h '+' '.join(['_']*i)+').symm' for i in range(1,6)]
    return 'first | '+' | '.join(exact+['grind (verbose := false)'+(f' (gen := {gen}) (ematch := {em})' if gen else '')+' only'])
def solve(a,b,gen=None,em=None):
    return [f'unfold L{a} at h',f'unfold L{b}','intro '+' '.join(sorted(vars(equation(b)[0])|vars(equation(b)[1]))),tactic(gen,em)]
def run(tag,src,timeout=180):
    path=P/(tag+'.lean');path.write_text(src)
    st=time.monotonic();p=subprocess.run([LEAN,str(path)],capture_output=True,text=True,timeout=timeout)
    out=p.stdout+p.stderr;P.joinpath(tag+'.log').write_text(out)
    accepted=set()
    for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out):
        ax=set((m.group(2) or '').replace(' ','').split(','))-{''}
        if ax <= {'propext','Classical.choice','Quot.sound'}:accepted.add(m.group(1))
    print(tag,len(accepted),p.returncode,round(time.monotonic()-st,2),flush=True)
    return accepted,p.returncode
def batches(tag,decls,preamble=header,size=20):
    good=set()
    ns=list(decls)
    def block(key,selected):
        try:
            ok,_=run(key,preamble+''.join(decls[n] for n in selected),timeout=12 if len(selected)>1 else 8)
            return set(selected)&ok
        except subprocess.TimeoutExpired:
            if len(selected)==1:
                print("TIMEOUT",key,selected[0],flush=True);return set()
            mid=len(selected)//2
            return block(key+"a",selected[:mid])|block(key+"b",selected[mid:])
    size=min(size,20)
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
        for result in ex.map(lambda pair:block(f'{tag}_{pair[0]}',pair[1]),[(k//size,ns[k:k+size]) for k in range(0,len(ns),size)]):
            good.update(result)
    return good
def bank_for(tag,rows):
    pairs=sorted({(a,c) for a,b in rows for c in vocab if c!=a and c!=b})
    ds={name('bridge',a,c):decl(name('bridge',a,c),a,c,solve(a,c)) for a,c in pairs}
    ok=batches(tag+'_probes',ds)
    bank={p for p in pairs if name('bridge',*p) in ok}
    src=header+''.join(ds[name('bridge',*p)] for p in sorted(bank))
    checked,rc=run(tag+'_Bank',src)
    assert rc==0 and checked==ok
    return bank,src,ds
def application(a,b,c):
    return [f'have aux : L{c} op := {name("bridge",a,c)} op h',f'unfold L{c} at aux']+solve(a,b)
def apps_for(tag,rows,bank,src):
    triples=sorted({(a,b,c) for a,b in rows for c in vocab if c!=a and c!=b and (a,c) in bank})
    ds={name('apply',a,b,c):decl(name('apply',a,b,c),a,b,application(a,b,c)) for a,b,c in triples}
    ok=batches(tag+'_applications',ds,src)
    return {p for p in triples if name('apply',*p) in ok},ds
freeze={'previous_revision':'2b7b2422ac5f52c5cbc2ca053a828a1fdf0186fc','source_revision':REV,'development':dev,'vocabulary':vocab,'popularity':dict(pop),'test':test,'negative_controls':[list(x) for x in neg],'candidate_count':len(raw),'label_sources':{f'{a}_{b}':labels[a,b] for a,b in test},'source_hashes':source_hashes,'prior_id_count':len(used),'protocol':'upstream unconditional theorem names (only) from first 3 VampireProven files; select hash before verifying; at most 7 attempts of 20k heartbeats each; every probe and application charged even when shared offline; bounded batch split and 8s leaf timeout; diagnostics disabled'}
P.joinpath('frozen.json').write_text(json.dumps(freeze,indent=2))
print('frozen',len(dev),len(test),len(neg),'vocab',vocab,flush=True)
dd={name('devdirect',a,b):decl(name('devdirect',a,b),a,b,solve(a,b)) for a,b in dev}
dgood=batches('dev_direct',dd)
hard=[p for p in dev if name('devdirect',*p) not in dgood]
assert hard
print('hard development',hard,flush=True)
dBank,dsrc,_=bank_for('Dev',hard)
dApps,_=apps_for('Dev',hard,dBank,dsrc)
# Estimate candidate rescue frequency on failures, with Laplace smoothing.
utility={c:(sum((a,b,c) in dApps for a,b in hard)+0.5)/(sum(c not in (a,b) for a,b in hard)+1) for c in vocab}
applicability={c:(sum((a,c) in dBank for a,b in hard if c not in (a,b))+0.5)/(sum(c not in (a,b) for a,b in hard)+1) for c in vocab}
learned={'hard_development':hard,'bank':sorted(dBank),'rescues':sorted(dApps),'utility':utility,'applicability':applicability}
P.joinpath('learned.json').write_text(json.dumps(learned,indent=2))
print('utility',utility,flush=True)
# No test outcome used above. Rank policies from frozen development labels.
def ranked(a,b,mode):
    pool=[c for c in vocab if c not in (a,b)]
    if mode=='popularity':return sorted(pool,key=lambda c:(-pop[c],c))
    if mode=='structural':return sorted(pool,key=lambda c:(distance(c,b),distance(c,a),c))
    if mode=='learned':return sorted(pool,key=lambda c:(-utility[c],-applicability[c],distance(c,b),c))
    def conditional(c):
        pairs=[(x,y,1/(1+distance(x,a)+distance(y,b))) for x,y in hard if c not in (x,y)]
        return (sum(w for x,y,w in pairs if (x,y,c) in dApps)+utility[c])/(sum(w for x,y,w in pairs)+1)
    return sorted(pool,key=lambda c:(-conditional(c),-applicability[c],distance(c,b),c))
rows=test+[(a,b) for a,b,_ in neg]
configs=[None,2,4,6,8,10,12]
gds={}
for a,b in rows:
    for i,config in enumerate(configs):gds[name('generic',a,b,i)]=decl(name('generic',a,b,i),a,b,solve(a,b,config,config))
    gds[name('wide',a,b)]=decl(name('wide',a,b),a,b,solve(a,b,12,12),140000)
gok=batches('test_direct',gds,size=40)
# Only consider probes when shared first search failed; all offline arms are charged as if run serially.
need=[p for p in rows if name('generic',*p,0) not in gok]
tBank,tsrc,probes=bank_for('Test',need)
tApps,ads=apps_for('Test',need,tBank,tsrc)
certnames=set();certdecls={**gds,**ads}
results=[]
for a,b in rows:
    row={'src':a,'dst':b,'negative':(a,b) not in test,'policies':{}}
    for mode in ['generic','wide','popularity','structural','learned','conditional']:
        if mode=='generic':
            ns=[name('generic',a,b,i) for i in range(len(configs))]
            done=next((i for i,n in enumerate(ns,1) if n in gok),None)
            if done:certnames.add(ns[done-1])
            row['policies'][mode]={'solved':bool(done),'attempts':done or len(ns)}
        elif mode=='wide':
            n=name('wide',a,b);ok=n in gok
            if ok:certnames.add(n)
            row['policies'][mode]={'solved':ok,'attempts':1}
        else:
            n=name('generic',a,b,0);ok=n in gok;cost=1;trace=[]
            if ok:certnames.add(n)
            else:
                for c in ranked(a,b,mode):
                    if cost>=7:break
                    cost+=1;probe=(a,c) in tBank;trace.append([c,'probe',probe])
                    if not probe or cost>=7:continue
                    cost+=1;ok=(a,b,c) in tApps;trace.append([c,'apply',ok])
                    if ok:certnames.add(name('apply',a,b,c));break
            row['policies'][mode]={'solved':ok,'attempts':cost,'trace':trace}
    results.append(row)
# Verify only admissible successes in fresh process with independently compiled bank.
certsrc=tsrc+''.join(certdecls[n] for n in sorted(certnames))
ok,rc=run('Certificates',certsrc)
assert rc==0 and certnames<=ok
# Verify the finite control witnesses using the same law definitions, no proof declarations.
cs=header
for i,(a,b,t) in enumerate(neg):
    ts=', '.join(map(str,t))
    cs+=f'def negop{i} (a b : Fin 2) : Fin 2 := (#[{ts}] : Array (Fin 2))[(a.val * 2 + b.val)]!\n'
    cs+=f'theorem neg_{i} : L{a} negop{i} ∧ ¬ L{b} negop{i} := by\n  unfold L{a} L{b}\n  decide\n#print axioms neg_{i}\n'
ok,rc=run('Countermodels',cs);assert rc==0 and len(ok)==len(neg)
assert all(not p['solved'] for r in results if r['negative'] for p in r['policies'].values())
# External reference: encode laws in first-order equality logic, distinct budget, no Lean certificate from Vampire.
def fof(t):
    return t.upper() if isinstance(t,str) else 'f('+fof(t[0])+','+fof(t[1])+')'
def law(i):
    l,r=equation(i);return '(! ['+','.join(v.upper() for v in sorted(vars(l)|vars(r)))+'] : ('+fof(l)+' = '+fof(r)+'))'
P.joinpath('tptp').mkdir(exist_ok=True)
def vamp(pair):
    a,b=pair;path=P/'tptp'/f'{a}_{b}.p'
    path.write_text(f'fof(source,axiom,{law(a)}).\nfof(target,conjecture,{law(b)}).\n')
    try:
        p=subprocess.run([VAMPIRE,'--mode','casc','--cores','1','-t','2',str(path)],capture_output=True,text=True,timeout=8)
        out=p.stdout+p.stderr
    except subprocess.TimeoutExpired:out='timeout'
    P.joinpath('tptp',f'{a}_{b}.log').write_text(out)
    return pair,('Theorem' if 'SZS status Theorem' in out else 'CounterSatisfiable' if 'SZS status CounterSatisfiable' in out else 'Unknown')
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:
    v=dict(ex.map(vamp,rows))
for r in results:r['vampire']=v[(r['src'],r['dst'])]
summary={}
for mode in results[0]['policies']:
    summary[mode]={'solved':sum(r['policies'][mode]['solved'] for r in results if not r['negative']),'positive_attempts':sum(r['policies'][mode]['attempts'] for r in results if not r['negative']),'false_accepts':sum(r['policies'][mode]['solved'] for r in results if r['negative'])}
summary['vampire']={'positive_status':dict(collections.Counter(r['vampire'] for r in results if not r['negative'])),'negative_status':dict(collections.Counter(r['vampire'] for r in results if r['negative']))}
out={'summary':summary,'results':results,'test_bank':sorted(tBank),'all_test_applications':sorted(tApps),'direct_verified':sorted(gok),'unique_certificates':len(certnames),'dev_probe_count':len({(a,c) for a,b in hard for c in vocab if c not in (a,b)})}
P.joinpath('outcomes.json').write_text(json.dumps(out,indent=2))
print(json.dumps(summary,indent=2),flush=True)
