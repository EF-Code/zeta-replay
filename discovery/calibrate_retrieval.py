"""Development calibration on the OLD human-nominated hints, not fresh tests.

Compare type-symbol and name-feature scoring. Rank of nominated premise is
diagnostic only: not every nominated premise is sufficient or necessary.
"""
import argparse,collections,concurrent.futures,json,math,os,re
from pathlib import Path
from discovery import textbook_transfer as prior
from discovery.stateful_textbook import ROOT,screen_query,NAME,sha,dump
STOP={"is","of","to","eq","iff","the","and","or","not","on","in","has","le","lt","self","inst","type","fun","h","a","b","c","x","y","z","mk","coe","map"}
def words(text):
    text=re.sub(r"([a-z0-9])([A-Z])",r"\1 \2",text)
    return set(w.lower() for w in re.findall(r"[A-Za-z]{2,}",text))-STOP
def main():
    p=argparse.ArgumentParser();p.add_argument("--lean",type=Path,required=True);p.add_argument("--proofnet",type=Path,required=True);p.add_argument("--modules",type=Path,required=True);p.add_argument("--index",type=Path,required=True);p.add_argument("--out",type=Path,required=True);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=True)
    env=os.environ.copy();env["LEAN_PATH"]=str(a.modules)+":"+env.get("LEAN_PATH","")
    hints=json.loads((ROOT/"experiments/textbook-transfer/hints.json").read_text())
    rows=[r for r in prior.source(a.proofnet) if r["case"] in hints]
    with concurrent.futures.ThreadPoolExecutor(4) as e:
        rows=list(e.map(lambda r:screen_query(r,str(a.lean.resolve()),a.out,env),rows))
    rows=[r for r in rows if r["elaboration"]=="elaborated"]
    queries={r["case"]:(set(r["query"]["whole"]),set(r["query"]["conclusion"]),words(" ".join(r["query"]["whole"]))) for r in rows}
    relevant=set().union(*(x|y for x,y,_ in queries.values()))
    df=collections.Counter();n=0;target={}
    names={hints[k]["lemma"] for k in queries}
    with a.index.open() as f:
        for l in f:
            d=json.loads(l);df.update(set(d["conclusion"])&relevant);n+=1
            if d["name"] in names:target[d["name"]]=d
    idf={x:math.log((n+1)/(df[x]+1)) for x in relevant}
    def scores(q,qc,qw,t,c,w,nw):
        base=sum(idf[x] for x in c&qc)+0.22*sum(idf[x] for x in w&q)-0.16*len(c-qc)
        whole=sum(idf[x] for x in w&q)+0.4*sum(idf[x] for x in c&qc)-0.25*len(w-q)
        shared=nw&qw
        lexical=2.5*len(shared)/(1+0.2*len(nw-qw))
        return (base,whole,whole+lexical)
    thresholds={}
    for k,(q,qc,qw) in queries.items():
        name=hints[k]["lemma"]
        if name not in target:continue
        t=target[name];thresholds[k]=scores(q,qc,qw,t,set(t["conclusion"]),set(t["whole"]),words(name))
    ranks={k:[1,1,1] for k in thresholds}
    with a.index.open() as f:
        for l in f:
            t=json.loads(l);name=t["name"]
            if not NAME.fullmatch(name) or name.startswith("_") or "._" in name:continue
            c=set(t["conclusion"]);w=set(t["whole"]);nw=words(name)
            for k,thr in thresholds.items():
                if name==hints[k]["lemma"]:continue
                q,qc,qw=queries[k];sc=scores(q,qc,qw,t,c,w,nw)
                for i in range(3):
                    if (round(sc[i],8),name)>(round(thr[i],8),hints[k]["lemma"]):ranks[k][i]+=1
    result={"index_rows":n,"nominated":len(hints),"elaborated":len(rows),"available":len(thresholds),"methods":["baseline","whole_type","whole_plus_name"],"rows":[{"case":k,"hint":hints[k]["lemma"],"ranks":dict(zip(["baseline","whole_type","whole_plus_name"],v))} for k,v in ranks.items()]}
    dump(a.out/"calibration.json",result)
    print(result)
if __name__=="__main__":main()
