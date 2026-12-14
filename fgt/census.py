"""Source-bound finite testbed certificates and independent replay."""
import json,hashlib
from collections import Counter,defaultdict
from itertools import product
from math import factorial
from pathlib import Path
from fgt.nielsen import (enumerate_pattern,patterns,COLORED_MOVES,PURE_MOVES,FULL_MOVES,
    graph,components,verify_graph,split_records,normalize,generated,ident,cycle,transpositions,
    conjugate,word_product,long_cycle,pattern)
from fgt.groups import mul
from fgt.orbit import inverse
from fgt.profile import factor
from fgt.characters import produce, verify

BASE_PATTERN=("T","T","C","C")

def canonical_json(x): return json.dumps(x,sort_keys=True,separators=(",",":"))
def digest(value): return hashlib.sha256(canonical_json(value).encode()).hexdigest()
def group_id(h): return digest(sorted(h))
def gtuple(t): return tuple(tuple(p) for p in t)
def serialized_profile(p):
    return [[list(map(list,k)),v] for k,v in sorted(p.items())]

def independent_closure(gens,n):
    e=ident(n); out={e}; pending=[e]
    # Left- rather than right-multiplication.
    while pending:
        x=pending.pop()
        for g in gens:
            y=mul(g,x)
            if y not in out: out.add(y); pending.append(y)
    return frozenset(out)

def independent_ordered_states(n,pat):
    """Independent fixed-cycle census using direct residual product and rotations."""
    c1,c2=[i for i,x in enumerate(pat) if x=="C"]
    t1,t2=[i for i,x in enumerate(pat) if x=="T"]
    s=cycle(n)
    rotations=[tuple((k+j)%n for k in range(n)) for j in range(n)]
    out=set()
    for a,b in product(transpositions(n),repeat=2):
        u=[ident(n)]*4;u[c1]=s;u[t1]=a;u[t2]=b
        # cyclic rotation of the equation puts the unknown at the end
        known=u[c2+1:]+u[:c2]
        u[c2]=inverse(word_product(known))
        u=tuple(u)
        if long_cycle(u[c2]) and len(independent_closure(u,n))==factorial(n):
            if word_product(u)!=ident(n): raise ValueError("product")
            out.add(min(conjugate(u,q) for q in rotations))
    return tuple(sorted(out))

def graph_record(states,words):
    edges=graph(states,words); cert=components(edges)
    return {"words":[list(w) for w in words],
            "edges":[[[j,list(q)] for j,q in row] for row in edges],
            "components":[[[j,list(path)] for j,path in sorted(c.items())] for c in cert]}

def prove(n):
    all_states=tuple(sorted(t for pat in patterns() for t in enumerate_pattern(n,pat)))
    ordered=tuple(t for t in all_states if pattern(t)==BASE_PATTERN)
    chars={}; records=[]
    for t in all_states:
        splits=[]
        for cut,a,b,h,ab in split_records(t):
            gid=group_id(h)
            if gid not in chars:
                c=produce(h); p=verify(h,c)
                if p is None: raise ValueError("producer certificate rejected")
                chars[gid]={"certificate":c,"profile":serialized_profile(p)}
            orders=[len(a),len(b),len(h),ab]
            indices=[len(a)//len(h),len(b)//len(h)]
            splits.append({"cut":list(cut),"orders":orders,"indices":indices,
                           "prime_budgets":[list(map(list,factor(x))) for x in orders+indices],
                           "intersection":gid})
        records.append({"tuple":[list(p) for p in t],"splits":splits})
    return {"version":"fgt-nielsen-v1","n":n,"pattern":["T","T","C","C"],
            "states":records,"characters":chars,
            "ordered_indices":[i for i,t in enumerate(all_states) if pattern(t)==BASE_PATTERN],
            "graphs":{"ordered_pure":graph_record(ordered,PURE_MOVES),
                      "ordered_colored":graph_record(ordered,COLORED_MOVES),
                      "full":graph_record(all_states,FULL_MOVES)}}

def exact_tree(x):
    if type(x) in (int,str): return True
    if type(x) is list: return all(exact_tree(v) for v in x)
    if type(x) is dict: return all(type(k) is str and exact_tree(v) for k,v in x.items())
    return False

def replay(data):
    if not exact_tree(data): raise ValueError("non-exact JSON value")
    n=data["n"]
    if n not in (5,6) or data["version"]!="fgt-nielsen-v1" or data["pattern"]!=list(BASE_PATTERN):
        raise ValueError("wrong scope")
    states=tuple(gtuple(r["tuple"]) for r in data["states"])
    expected=tuple(sorted(t for pat in patterns() for t in independent_ordered_states(n,pat)))
    if states!=expected: raise ValueError("incomplete/extra/reordered census")
    ordered_indices=[i for i,t in enumerate(states) if pattern(t)==BASE_PATTERN]
    if ordered_indices!=data["ordered_indices"]: raise ValueError("ordered index mismatch")
    chars=data["characters"]; verified={}; ordered_profiles=Counter(); full_profiles=Counter()
    for i,(t,r) in enumerate(zip(states,data["states"])):
        if [x["cut"] for x in r["splits"]]!=[[0,1],[0,2],[0,3]]: raise ValueError("cut coverage")
        for rec in r["splits"]:
            L=rec["cut"]; R=[j for j in range(4) if j not in L]
            a=independent_closure([t[j] for j in L],n); b=independent_closure([t[j] for j in R],n); h=a&b
            # AB cardinality by literal enumeration unless containment makes it exact.
            ab=max(len(a),len(b)) if a<=b or b<=a else len({mul(x,y) for x in a for y in b})
            orders=[len(a),len(b),len(h),ab]; indices=[len(a)//len(h),len(b)//len(h)]
            if (len(a)*len(b)!=len(h)*ab or orders!=rec["orders"] or indices!=rec["indices"]
                or [list(map(list,factor(x))) for x in orders+indices]!=rec["prime_budgets"]):
                raise ValueError("budget mismatch")
            gid=group_id(h)
            if gid!=rec["intersection"]: raise ValueError("group provenance mismatch")
            if gid not in verified:
                c=chars[gid]; p=verify(h,c["certificate"])
                if p is None or serialized_profile(p)!=c["profile"]: raise ValueError("degree certificate mismatch")
                verified[gid]=tuple(sorted(d for d,e in c["certificate"]["blocks"]))
            ds=verified[gid]; full_profiles[ds]+=1
            if i in ordered_indices: ordered_profiles[ds]+=1
    if set(verified)!=set(chars): raise ValueError("unused character certificate")
    comps={}
    ordered=tuple(states[i] for i in ordered_indices)
    for name,ss,words in (("ordered_pure",ordered,PURE_MOVES),("ordered_colored",ordered,COLORED_MOVES),("full",states,FULL_MOVES)):
        g=data["graphs"][name]
        if [list(w) for w in words]!=g["words"]: raise ValueError("move mismatch")
        edges=tuple(tuple((j,tuple(q)) for j,q in row) for row in g["edges"])
        cs=tuple({j:tuple(path) for j,path in comp} for comp in g["components"])
        if sum(len(c) for c in cs)!=sum(len(c) for c in g["components"]) or not verify_graph(ss,words,edges,cs):
            raise ValueError("orbit certificate mismatch")
        comps[name]=[len(c) for c in cs]
    by_order=defaultdict(set)
    for ds in verified.values(): by_order[sum(d*d for d in ds)].add(ds)
    return {"n":n,"ordered_classes":len(ordered),"full_classes":len(states),
            "ordered_cuts":3*len(ordered),"full_cuts":3*len(states),"literal_intersections":len(verified),
            "component_sizes":comps,"profiles_by_order":{str(k):[list(ds) for ds in sorted(v)] for k,v in sorted(by_order.items())},
            "ordered_degree_counts":[[list(ds),count] for ds,count in sorted(ordered_profiles.items())],
            "full_degree_counts":[[list(ds),count] for ds,count in sorted(full_profiles.items())]}

def main():
    import argparse
    parser=argparse.ArgumentParser(); parser.add_argument("--produce",action="store_true")
    parser.add_argument("--directory",default="data"); args=parser.parse_args()
    root=Path(args.directory)
    for n in (5,6):
        path=root/f"nielsen-s{n}-v1.json"
        if args.produce:
            data=prove(n); path.write_text(canonical_json(data)+"\n")
        else: data=json.loads(path.read_text())
        summary=replay(data); summary["sha256"]=digest(data)
        print(json.dumps(summary,sort_keys=True),flush=True)

if __name__=="__main__": main()
