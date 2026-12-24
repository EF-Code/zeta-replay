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
