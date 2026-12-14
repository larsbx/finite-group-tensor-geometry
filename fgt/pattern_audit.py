"""Every conflicting pair of distinct degree vectors in positive budget buckets."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import gzip,json
from fgt.census import canonical_json,digest
from fgt.patterns import Engine,components,PURE_MOVES,coloured_words,collision_kind

def audit(n,data):
    engine=Engine(n,data["characters"]);results={}
    for row in data["patterns"]:
        if not row["states"] or row["coloured"]["category"]==0:continue
        pat=tuple(map(tuple,row["pattern"]))
        states=engine.enumerate(pat);rows=[engine.row(t) for t in states]
        if digest(rows)!=row["row_digest"]:raise ValueError("row binding")
        words=coloured_words(pat);col=engine.graph(states,words);pure=tuple(r[:len(PURE_MOVES)] for r in col)
        result={}
        for mode,edges in (("pure",pure),("coloured",col)):
            counts=[0]*4;secondary=Counter();uniform=Counter();buckets=0;evidence=[]
            for comp in components(edges):
                same=defaultdict(set)
                for i in comp:
                    b,p=rows[i];same[b].add(p)
                for b,profiles in same.items():
                    if len(profiles)<2:continue
                    buckets+=1
                    for a,c in combinations(sorted(profiles),2):
                        k=collision_kind(b,a,c);counts[k]+=1
                        evidence.append([min(comp),b,a,c,k])
                        if k==3:
                            sizes=tuple(r[2] for r in b);j=sizes.index(min(sizes))
                            from fgt.patterns import tail_dominates
                            if all(tail_dominates(ds,x[j]) for x in (a,c) for i,ds in enumerate(x) if i!=j):
                                uniform["tail_guard"]+=1
                            else:uniform["cubic_only"]+=1
                        if k==1:
                            sizes=tuple(r[2] for r in b);m=min(sizes);cs=[i for i,x in enumerate(sizes) if x==m]
                            if len(cs)==1 and a[cs[0]]==c[cs[0]]==(1,)*m:
                                secondary["same_unique_abelian_min"]+=1
                            elif len(cs)==1 and a[cs[0]]==c[cs[0]]==(1,1,2) and min(sizes[i] for i in range(3) if i!=cs[0])>=8:
                                secondary["same_unique_s3_min_gap8"]+=1
                            else:secondary["other"]+=1
            result[mode]={"distinct_profile_pairs":counts,"conflicting_buckets":buckets,"secondary":dict(secondary),"uniform":dict(uniform),"evidence":evidence}
        results[canonical_json(pat)]=result
    return {"n":n,"source_digest":digest(data),"patterns":results}

def counts(a):
    return {mode:{"pairs":[sum(x[mode]["distinct_profile_pairs"][k] for x in a["patterns"].values()) for k in range(4)],
                  "buckets":sum(x[mode]["conflicting_buckets"] for x in a["patterns"].values()),
                  "secondary_same_unique_abelian_min":sum(x[mode]["secondary"].get("same_unique_abelian_min",0) for x in a["patterns"].values()),
                  "secondary_same_unique_s3_min_gap8":sum(x[mode]["secondary"].get("same_unique_s3_min_gap8",0) for x in a["patterns"].values()),
                  "uniform_tail_guard":sum(x[mode]["uniform"].get("tail_guard",0) for x in a["patterns"].values()),
                  "uniform_cubic_only":sum(x[mode]["uniform"].get("cubic_only",0) for x in a["patterns"].values())}
            for mode in ("pure","coloured")}

if __name__=="__main__":
    import sys
    out=[]
    for n in (5,6):
        data=json.loads(gzip.decompress(Path(f"data/anchored-patterns-s{n}-v1.json.gz").read_bytes()))
        a=audit(n,data);out.append(a);print(n,json.dumps(counts(a),sort_keys=True),flush=True)
    text=canonical_json(out)+"\n"
    path=Path("data/anchored-conflict-audit-v1.json")
    if "--produce" in sys.argv:path.write_text(text)
    elif path.read_text()!=text:raise SystemExit("pair conflict audit drift")
