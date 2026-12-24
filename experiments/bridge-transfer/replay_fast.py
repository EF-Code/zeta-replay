"""Post-hoc proof-guided replay of unit equality steps from public Vampire TPTP traces.
The source and target remain the original Lean equations. No axioms are introduced.
Unsupported clauses are skipped, and final output must kernel-check.
"""
from laws import *
MAX_STEPS=180
def parse_pair(s):
    tok=re.findall(r'[A-Za-z][A-Za-z0-9_]*|[(),=]',s);i=0
    def t():
        nonlocal i
        x=tok[i];i+=1
        if x=='f':
            assert tok[i]=='(';i+=1;a=t();assert tok[i]==',';i+=1;b=t();assert tok[i]==')';i+=1;return (a,b)
        return x
    a=t();assert tok[i]=='=';i+=1;b=t();assert i==len(tok);return a,b
def mapterm(t,f):return f(t) if isinstance(t,str) else tuple(mapterm(x,f) for x in t)
def points(t,p=()):
    yield p,t
    if not isinstance(t,str):
        yield from points(t[0],p+(0,));yield from points(t[1],p+(1,))
def replace(t,p,x):
    if not p:return x
    return tuple(replace(c,p[1:],x) if j==p[0] else c for j,c in enumerate(t))
def apply_sub(t,sub):
    if isinstance(t,str):return apply_sub(sub[t],sub) if t in sub else t
    return tuple(apply_sub(c,sub) for c in t)
def unify(a,b,sub):
    a,b=apply_sub(a,sub),apply_sub(b,sub)
    if a==b:return True
    if isinstance(a,str) and a.startswith('?'):
        if a in vars(b):return False
        sub[a]=b;return True
    if isinstance(b,str) and b.startswith('?'):return unify(b,a,sub)
    if isinstance(a,str) or isinstance(b,str):return False
    return unify(a[0],b[0],sub) and unify(a[1],b[1],sub)
def instantiate(eq,prefix):
    l,r,vs,n=eq
    m={v:'?'+prefix+v for v in vs}
    return mapterm(l,lambda x:m.get(x,x)),mapterm(r,lambda x:m.get(x,x)),[m[v] for v in vs],n
def lean_term(t):
    if isinstance(t,str):return t
    return f'(op {lean_term(t[0])} {lean_term(t[1])})'
def fill(t,sub,default):
    return mapterm(apply_sub(t,sub),lambda x:default if x.startswith('?') else x)
def call(n,vs,sub,default,flip):
    q='('+n+(' '+' '.join(lean_term(fill(v,sub,default)) for v in vs) if vs else '')+')'
    return q+'.symm' if flip else q
def prove(tgt,eqs,default,parents=None):
    l,r=tgt
    if l==r:return 'rfl'
    for eq in eqs:
        a,b,vs,n=instantiate(eq,'d')
        for flip,(x,y) in enumerate([(a,b),(b,a)]):
            sub={}
            if unify(x,l,sub) and unify(y,r,sub):return call(n,vs,sub,default,flip)
    # A superposition is one equality replacement within another equality,
    # with fresh parent variables and a jointly checked substitution.
    selected=eqs if parents is None else [e for e in eqs if e[3] in parents]
    for qe in selected:
        qa,qb,qv,qn=instantiate(qe,'q')
        for pe in selected:
            pa,pb,pv,pn=instantiate(pe,'p')
            for qflip,(qs,qo) in enumerate([(qa,qb),(qb,qa)]):
                for pflip,(ps,pr) in enumerate([(pa,pb),(pb,pa)]):
                    for p,subterm in points(qs):
                        if isinstance(subterm,str) and subterm.startswith('?'):continue
                        rewritten=replace(qs,p,pr)
                        for flip,(x,y) in enumerate([(l,r),(r,l)]):
                            sub={}
                            if not(unify(subterm,ps,sub) and unify(rewritten,x,sub) and unify(qo,y,sub)):continue
                            context=replace(qs,p,'hole');context=lean_term(fill(context,sub,default))
                            qcall=call(qn,qv,sub,default,qflip);pcall=call(pn,pv,sub,default,pflip)
                            expr=f'(Eq.trans (congrArg (fun hole : G => {context}) {pcall}).symm {qcall})'
                            return expr+'.symm' if flip else expr
    return None
def extract_steps(log):
    for m in re.finditer(r'fof\((f\d+),(\w+),\(\s*(.*?)\),\s*((?:file|inference|introduced)\(.*?\))\)\.',log,re.S):
        n,role,form,inf=m.groups()
        if role not in ('axiom','plain','definition') or '!=' in form or '$false' in form or '~' in form or '?' in form:continue
        # Only accept unit equations with optional universal prefix.
        form=re.sub(r'^\(*\s*!\s*\[[^\]]*\]\s*:\s*','',form.strip())
        form=form.strip('() \n')
        if form.count('=')!=1:continue
        # Strip outer parentheses, not nested function parentheses.
        # Repair a trailing ')' removed by strip only until balanced.
        while form.count('(')>form.count(')'):form+=')'
        try:l,r=parse_pair(form)
        except (AssertionError,IndexError):continue
        parents=set(re.findall(r'\bf\d+\b',inf))
        yield n,role,l,r,parents
def replay(a,b,log):
    l,r=equation(a);sv=sorted(vars(l)|vars(r));src=(mapterm(l,lambda x:'u'+x),mapterm(r,lambda x:'u'+x),['u'+x for x in sv],'h')
    tl,tr=equation(b);gv=sorted(vars(tl)|vars(tr));sk={f'sK{i}':v for i,v in enumerate(gv)};defs={};eqs=[src];steps=[]
    def expand(t):
        if isinstance(t,str):return defs.get(t,sk.get(t,'v'+t[1:] if re.fullmatch(r'X\d+',t) else t))
        return tuple(expand(c) for c in t)
    for n,role,l,r,parents in extract_steps(log):
        if role=='definition':
            if isinstance(l,str) and l.startswith('sF'):defs[l]=expand(r)
            elif isinstance(r,str) and r.startswith('sF'):defs[r]=expand(l)
            continue
        l,r=expand(l),expand(r)
        if any(not re.fullmatch(r'v\d+|[a-z]',x) for x in vars(l)|vars(r)):continue
        vs=sorted(x for x in vars(l)|vars(r) if re.fullmatch(r'v\d+',x))
        pool=[e for e in eqs if e[3]=='h' or e[3] in parents]
        proof=prove((l,r),pool,gv[0])
        if not proof:proof=prove((l,r),eqs,gv[0],parents=set())
        if not proof:continue
        # universal equality is checked in its local context at elaboration.
        bind=(' ('+' '.join(vs)+' : G)') if vs else ''
        steps.append(f'have {n}{bind} : {lean_term(l)} = {lean_term(r)} := by exact {proof}')
        eqs.append((l,r,vs,n))
        q=prove((tl,tr),eqs,gv[0],parents=set())
        if q:
            return ['unfold L'+str(a)+' at h','unfold L'+str(b),'intro '+' '.join(gv)]+steps+['exact '+q]
        if len(steps)>MAX_STEPS:break
    return None
# New reconstruction arm: all 48 proof traces. The proof must compile independently;
# availability of a Vampire status is not itself counted as Lean success.
m=json.load(open('frozen.json'));pairs=m['test']
ids=sorted({i for a,b in pairs for i in (a,b)})
head='import Lean\nset_option warningAsError true\nset_option linter.unusedVariables false\n'+'\n'.join(map(form,ids))+'\n'
ds={};counts={}
for a,b in pairs:
    ua=P/'tptp'/f'{a}_{b}.log'
    if not ua.exists():continue
    steps=replay(a,b,ua.read_text())
    if steps:
        n=f'replay_{a}_{b}';ds[n]=f'\nset_option maxHeartbeats 20000 in\ntheorem {n} {{G : Type}} (op : G → G → G) (h : L{a} op) : L{b} op := by\n'+'\n'.join('  '+s for s in steps)+f'\n#print axioms {n}\n';counts[n]=len(steps)-4
print('generated',len(ds),flush=True)
path=P/'FastReplayAttempts.lean';path.write_text(head+''.join(ds.values()))
p=subprocess.run([LEAN,str(path)],capture_output=True,text=True,timeout=120);out=p.stdout+p.stderr;P.joinpath('FastReplayAttempts.log').write_text(out)
ok=set()
for mm in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out):
 if set((mm.group(2) or '').replace(' ','').split(','))-{''} <= {'propext','Classical.choice','Quot.sound'}:ok.add(mm.group(1))
assert ok<=set(ds)
path=P/'FastReplayCertificates.lean';path.write_text(head+''.join(ds[n] for n in sorted(ok)))
p=subprocess.run([LEAN,str(path)],capture_output=True,text=True,timeout=120);P.joinpath('FastReplayCertificates.log').write_text(p.stdout+p.stderr);assert p.returncode==0
print('Lean certified',len(ok),'of',len(pairs),flush=True)
P.joinpath('fast_replay_results.json').write_text(json.dumps({'generated':len(ds),'verified':sorted(ok),'n':len(pairs),'step_counts':{n:counts[n] for n in sorted(ok)}},indent=2))
