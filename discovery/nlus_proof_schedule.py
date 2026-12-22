"""Deterministic proof-obligation simulation, not Lean or universal search.
Each rule resolves one obligation into zero or more ordered subgoals.
Costs and policy priors are synthetic, specified before search.
"""
from dataclasses import dataclass
from fractions import Fraction
from heapq import heappush, heappop
import json, random, statistics

@dataclass(frozen=True)
class Rule:
    children: tuple
    cost: int
    weight: int

class Exhausted(Exception): pass

class Meter:
    def __init__(self, limit):
        self.limit = limit
        self.work = self.forward = self.replay = self.copy = self.verify = 0
        self.expanded = self.saved = self.peak = 0
    def charge(self, kind, n):
        if self.work+n > self.limit:
            raise Exhausted
        self.work += n
        setattr(self,kind,getattr(self,kind)+n)
    def save(self):
        self.charge("copy",2)
        self.saved+=1
        self.peak=max(self.peak,self.saved)
    def drop(self): self.saved-=1

def actions(graph, state):
    if not state: return ()
    return graph[state[0]]

def step(state, rule): return rule.children+state[1:]

def verify(graph, path):
    # Independent chronological witness replay, without scheduler state.
    pending=["root"]
    for i in path:
        if not pending: return False
        options=graph[pending.pop(0)]
        if not 0<=i<len(options): return False
        pending[:0]=options[i].children
    return not pending

def recover(graph, prefix, meter, state=("root",), skip=0):
    for i in prefix[skip:]:
        rule=actions(graph,state)[i]
        meter.charge("replay",rule.cost)
        state=step(state,rule)
    return state

def result(meter, path, graph):
    if path is not None:
        meter.charge("verify",len(path)+1)
        assert verify(graph,path)
    return path

def priority_search(graph, estimates, meter, policy):
    queue=[]
    heappush(queue,(0,(),Fraction(1),0))
    while queue:
        _, path,mass,g=heappop(queue)
        state=recover(graph,path,meter)
        meter.expanded+=1
        if not state: return result(meter,path,graph)
        opts=actions(graph,state)
        weight=sum(r.weight for r in opts)
        for i,r in enumerate(opts):
            child=step(state,r)
            meter.charge("forward",r.cost)
            cg=g+r.cost
            cp=mass*Fraction(r.weight,weight)
            h=sum(estimates[s] for s in child)
            score={"greedy":h,"cost_graph":cg+h,"levin":Fraction(cg,1)/cp}[policy]
            heappush(queue,(score,path+(i,),cp,cg))
    return None

def segmented(graph,meter,slots):
    # Finite staged segment search inspired by snapshot_segments.py.
    # Uniform-cost phases double. An edge is admitted iff the local
    # cumulative forward cost divided by global path prior fits phase L.
    # At a segment boundary, save current state and restart the local
    # cost accumulator. Every actual replay, copy, and check is charged.
    def phase(limit):
        def visit(base,base_state,base_mass,level,path,local,mass):
            if level: meter.charge("copy",1)
            st=recover(graph,path,meter,base_state,len(base))
            meter.expanded+=1
            if not st: return result(meter,path,graph)
            opts=actions(graph,st)
            weight=sum(r.weight for r in opts)
            for i,r in enumerate(opts):
                cp=mass*Fraction(r.weight,weight)
                if Fraction(local+r.cost,1)/cp > limit:
                    # Only split when the edge can fit a fresh segment.
                    if level<slots and local and Fraction(r.cost,1)/cp<=limit:
                        meter.save()
                        try:
                            if level+1: meter.charge("copy",1)
                            meter.charge("forward",r.cost)
                            ans=visit(path,st,mass,level+1,path+(i,),r.cost,cp)
                            if ans is not None: return ans
                        finally: meter.drop()
                    continue
                meter.charge("forward",r.cost)
                ans=visit(base,base_state,base_mass,level,path+(i,),local+r.cost,cp)
                if ans is not None: return ans
            return None
        return visit((),("root",),Fraction(1),0,(),0,Fraction(1))
    # Stages bounded by total meter; each explored phase costs at least one
    # unit, even when no edge is admitted.
    limit=1
    while True:
        meter.charge("forward",1)
        ans=phase(limit)
        if ans is not None: return ans
        limit*=2

def fixtures():
    # 4 families x 16 seeds; graphs generated before any method is run.
    # Trap route is a dead end; one correct route expands ordered obligations.
    for family in ("early_branch","late_branch","split","misleading_prior"):
        for seed in range(16):
            rng=random.Random(seed)
            graph={"dead":()}
            estimates={"dead":2}
            length=4+rng.randrange(5)
            prev="finish"
            graph[prev]=(Rule((),1,1),)
            estimates[prev]=1
            for depth in reversed(range(length)):
                key=f"x{depth}"
                cost=(12+rng.randrange(10) if family=="late_branch" and depth<3 else 1+rng.randrange(4))
                distract=family!="late_branch" or depth>=3
                children=(prev,)
                if family=="split" and depth%2==0:
                    aux=f"a{depth}"
                    graph[aux]=(Rule((),1+rng.randrange(3),1),)
                    estimates[aux]=1
                    children+=(aux,)
                wanted=Rule(children,cost,1 if family=="misleading_prior" else 4)
                bad=Rule(("dead",),1,9 if family=="misleading_prior" else 1)
                graph[key]=(bad,wanted) if distract and rng.randrange(2) else ((wanted,bad) if distract else (wanted,))
                estimates[key]=1+len(children)
                prev=key
            graph["root"]=(Rule((prev,),3,1),)
            estimates["root"]=2
            yield family,seed,graph,estimates

def run(budget=1200):
    rows=[]
    for family,seed,graph,h in fixtures():
        # Independent satisfiability oracle over acyclic graph, no scheduling.
        def possible(goal):
            return any(all(possible(x) for x in r.children) for r in graph[goal])
        assert possible("root")
        for policy in ("greedy","cost_graph","levin","segments_0","segments_1","segments_2"):
            m=Meter(budget)
            try:
                path=segmented(graph,m,int(policy[-1])) if policy.startswith("segments") else priority_search(graph,h,m,policy)
            except Exhausted: path=None
            assert m.work<=budget and m.work==m.forward+m.replay+m.copy+m.verify
            assert m.peak <= (int(policy[-1]) if policy.startswith("segments") else 0)
            rows.append(dict(family=family,seed=seed,policy=policy,solved=path is not None,
                             witness=list(path) if path is not None else None,**vars(m)))
    return rows

def controls():
    g={"root":(Rule(("a","b"),1,1),),"a":(Rule((),1,1),),"b":(Rule((),1,1),)}
    assert verify(g,(0,0,0))
    assert not verify(g,(0,0))
    assert not verify(g,(0,0,0,0))
    assert not verify(g,(1,))
    impossible={"root":(Rule(("dead",),1,1),),"dead":()}
    for p in ("greedy","cost_graph","levin"):
        assert priority_search(impossible,{"root":1,"dead":1},Meter(20),p) is None
    for slots in range(3):
        m=Meter(20)
        try: ans=segmented(impossible,m,slots)
        except Exhausted: ans=None
        assert ans is None and m.work<=20
    return 10

def summary(rows):
    out={}
    for family in sorted(set(r["family"] for r in rows))+["all"]:
        out[family]={}
        for policy in sorted(set(r["policy"] for r in rows)):
            subset=[r for r in rows if r["policy"]==policy and (family=="all" or r["family"]==family)]
            solved=[r for r in subset if r["solved"]]
            out[family][policy]={"solved":len(solved),"total":len(subset),"median_work_all":statistics.median(r["work"] for r in subset),
                                 "median_work_solved":statistics.median(r["work"] for r in solved) if solved else None,
                                 "median_replay_all":statistics.median(r["replay"] for r in subset)}
    return out

if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument("--budget",type=int,default=1200)
    p.add_argument("--raw",action="store_true")
    args=p.parse_args()
    controls()
    rows=run(args.budget)
    print(json.dumps({"budget":args.budget,"summary":summary(rows),**({"rows":rows} if args.raw else {})},indent=2))

