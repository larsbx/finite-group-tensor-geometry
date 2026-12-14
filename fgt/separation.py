"""Equal-budget, strictly separating Nielsen-orbit certificates.

The two fixed witnesses have unique minimal intersections. All three literal
balanced budgets are preserved by one pure braid generator. The full ordered
inner Nielsen carriers for these conjugacy patterns are independently enumerated.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations,product
from math import factorial
from pathlib import Path
import json
from fgt.nielsen import (normalize,cycle,ident,word_product,generated,action,
    split_records,PURE_MOVES,conjugate,graph,components,verify_graph)
from fgt.census import (group_id,serialized_profile,digest,canonical_json,
    independent_closure,gtuple,exact_tree,graph_record)
from fgt.groups import mul
from fgt.orbit import inverse
from fgt.characters import produce,verify,pow_perm
from fgt.profile import factor

# Explicit source witnesses (zero-based image notation). No random search
# is trusted by the certificate. Both have path sigma_1^2.
SEEDS={
  5:((0,1,4,2,3),(2,4,1,0,3),(0,1,3,2,4),(2,3,4,1,0)),
  6:((4,1,0,3,5,2),(1,2,3,4,5,0),(4,2,1,0,3,5),(2,3,0,1,5,4))}
PATH=(0,0)
CUT={5:(0,2),6:(0,3)}
# Products r^i*s^j certify the small group structure directly.
NORMAL_FORMS={
  5:(((0,1,3,4,2),(0,1,2,4,3)),((1,4,2,3,0),(0,1,3,2,4))),
  6:(((2,1,5,3,0,4),(0,3,4,1,2,5)),((0,4,2,5,3,1),(2,1,0,3,4,5)))}

def cycle_type(p):
    remaining=set(range(len(p))); lengths=[]
    while remaining:
        x=min(remaining); k=0
        while x in remaining:
            remaining.remove(x);k+=1;x=p[x]
        lengths.append(k)
    return tuple(sorted(lengths))

@lru_cache(maxsize=None)
def type_classes(n):
    d=defaultdict(list)
    for p in permutations(range(n)):d[cycle_type(p)].append(p)
    return {k:tuple(v) for k,v in d.items()}

def enumerate_typed(n,pat,*,independent=False):
    """Fix the long cycle; two independent choices of solved entry and closure."""
    if n not in SEEDS or len(pat)!=4 or len(set(pat))!=4 or pat.count((n,))!=1:
        raise ValueError("unsupported typed census")
    cls=type_classes(n); anchor=pat.index((n,))
    others=sorted((i for i in range(4) if i!=anchor),key=lambda i:(len(cls[pat[i]]),i))
    derived=others[-2 if independent else -1]
    i,j=[k for k in others if k!=derived]
    states=set()
    for a,b in product(cls[pat[i]],cls[pat[j]]):
        t=[ident(n)]*4;t[anchor]=cycle(n);t[i]=a;t[j]=b
        if independent:
            pre=word_product(t[:derived]) if derived else ident(n)
            post=word_product(t[derived+1:]) if derived<3 else ident(n)
            t[derived]=mul(inverse(pre),inverse(post))
        else:t[derived]=inverse(word_product(t[derived+1:]+t[:derived]))
        t=tuple(t)
        if cycle_type(t[derived])!=pat[derived] or word_product(t)!=ident(n):continue
        if independent:
            if len(independent_closure(t,n))!=factorial(n): continue
            canonical=min(conjugate(t,tuple((k+l)%n for k in range(n))) for l in range(n))
        else:
            if len(generated(t))!=factorial(n):continue
            canonical=normalize(t)
        states.add(canonical)
    return tuple(sorted(states))

def check_small_group(h,r,s,m,commuting):
    """Exact certificate of C_m x C2 or dihedral group of order 2m."""
    n=len(r);e=ident(n)
    if pow_perm(r,m)!=e or any(pow_perm(r,k)==e for k in range(1,m)):return False
    if s==e or mul(s,s)!=e:return False
    if commuting:
        if mul(s,r)!=mul(r,s):return False
    elif mul(mul(s,r),s)!=inverse(r):return False
    coords={mul(pow_perm(r,k),pow_perm(s,j)) for k in range(m) for j in (0,1)}
    return len(coords)==2*m and coords==h

def records(t,chars):
    result=[]
    for cut,a,b,h,ab in split_records(t):
        gid=group_id(h)
        if gid not in chars:
            c=produce(h);p=verify(h,c)
            if p is None:raise ValueError("character certificate rejected")
            chars[gid]={"certificate":c,"profile":serialized_profile(p)}
        orders=[len(a),len(b),len(h),ab];idx=[len(a)//len(h),len(b)//len(h)]
        result.append({"cut":list(cut),"orders":orders,"indices":idx,
            "prime_budgets":[list(map(list,factor(x))) for x in orders+idx],"intersection":gid})
    return result

def produce_orbit(n):
    before=SEEDS[n];after=action(before,PATH);pat=tuple(map(cycle_type,before))
    states=enumerate_typed(n,pat);chars={}
    recs=[{"tuple":[list(p) for p in t],"splits":records(t,chars)} for t in states]
    raw=[]
    for x,(r,s) in zip((before,after),NORMAL_FORMS[n]):
        canonical,q=normalize(x,witness=True)
        raw.append({"tuple":[list(p) for p in x],"splits":records(x,chars),
                    "normal_form_generators":[list(r),list(s)],
                    "normalized_index":states.index(canonical),"conjugator":list(q)})
    return {"version":"fgt-separation-v1","n":n,"pattern":[list(c) for c in pat],
        "states":recs,"characters":chars,"graph":graph_record(states,PURE_MOVES),
        "witness":{"path":list(PATH),"cut":list(CUT[n]),"endpoints":raw}}

def check_row(t,row,n,chars,accepted):
    if [s["cut"] for s in row["splits"]]!=[[0,1],[0,2],[0,3]]:raise ValueError("split coverage")
    hs=[]
    for rec in row["splits"]:
        L=rec["cut"];R=[j for j in range(4) if j not in L]
        a=independent_closure([t[j] for j in L],n); b=independent_closure([t[j] for j in R],n);h=a&b
        ab=max(len(a),len(b)) if a<=b or b<=a else len({mul(x,y) for x in a for y in b})
        orders=[len(a),len(b),len(h),ab];idx=[len(a)//len(h),len(b)//len(h)]
        if len(a)*len(b)!=len(h)*ab or orders!=rec["orders"] or rec["indices"]!=idx or rec["prime_budgets"]!=[list(map(list,factor(x))) for x in orders+idx]:
            raise ValueError("budget mismatch")
        gid=group_id(h)
        if gid!=rec["intersection"]:raise ValueError("intersection binding")
        if gid not in accepted:
            c=chars[gid];p=verify(h,c["certificate"])
            if p is None or serialized_profile(p)!=c["profile"]:raise ValueError("character evidence mismatch")
            accepted[gid]=tuple(sorted(d for d,e in c["certificate"]["blocks"]))
        hs.append((h,accepted[gid]))
    return hs

def replay_orbit(data):
    if not exact_tree(data) or data["version"]!="fgt-separation-v1":raise ValueError("non-exact or wrong format")
    n=data["n"]
    if n not in SEEDS:raise ValueError("wrong n")
    pat=tuple(map(tuple,data["pattern"]))
    if pat!=tuple(map(cycle_type,SEEDS[n])):raise ValueError("wrong pattern")
    states=tuple(gtuple(r["tuple"]) for r in data["states"])
    if states!=enumerate_typed(n,pat,independent=True):raise ValueError("ordered census mismatch")
    g=data["graph"]
    if g["words"]!=[list(w) for w in PURE_MOVES]:raise ValueError("wrong pure braid words")
    edges=tuple(tuple((j,tuple(q)) for j,q in row) for row in g["edges"])
    cs=tuple({j:tuple(path) for j,path in comp} for comp in g["components"])
    if sum(len(c) for c in cs)!=sum(len(c) for c in g["components"]) or not verify_graph(states,PURE_MOVES,edges,cs):
        raise ValueError("orbit certificate mismatch")
    accepted={};chars=data["characters"];byorder=defaultdict(set);bybudget=defaultdict(set)
    for t,row in zip(states,data["states"]):
        hs=check_row(t,row,n,chars,accepted)
        for h,ds in hs:byorder[len(h)].add(ds)
        budget=tuple(tuple(rec["orders"]) for rec in row["splits"])
        bybudget[budget].add(tuple(ds for h,ds in hs))
    w=data["witness"];raw=w["endpoints"]
    if len(raw)!=2 or w["path"]!=list(PATH) or w["cut"]!=list(CUT[n]):raise ValueError("witness scope")
    t,u=map(lambda r:gtuple(r["tuple"]),raw)
    if t!=SEEDS[n] or t==u or u!=action(t,PATH):raise ValueError("literal Hurwitz path")
    ix=[]
    for x,row in zip((t,u),raw):
        q=tuple(row["conjugator"]);j=row["normalized_index"]
        if not 0<=j<len(states) or tuple(sorted(q))!=ident(n) or conjugate(x,q)!=states[j] or normalize(x)!=states[j]:
            raise ValueError("normalized witness binding")
        if tuple(map(cycle_type,x))!=pat or word_product(x)!=ident(n) or len(independent_closure(x,n))!=factorial(n):
            raise ValueError("invalid source tuple")
        ix.append(j)
    if ix[0]==ix[1] or not any(set(ix)<=set(c) for c in cs):raise ValueError("not distinct states in same orbit")
    rs=[check_row(x,row,n,chars,accepted) for x,row in zip((t,u),raw)]
    if [x["orders"] for x in raw[0]["splits"]]!=[x["orders"] for x in raw[1]["splits"]] or [x["prime_budgets"] for x in raw[0]["splits"]]!=[x["prime_budgets"] for x in raw[1]["splits"]]:
        raise ValueError("not collision of entire budgets")
    cutidx=[tuple(x["cut"]) for x in raw[0]["splits"]].index(CUT[n])
    sizes=[x["orders"][2] for x in raw[0]["splits"]]
    if sizes[cutidx]!=min(sizes) or sizes.count(min(sizes))!=1:raise ValueError("not unique minimizer")
    h,k=rs[0][cutidx][0],rs[1][cutidx][0];d,e=rs[0][cutidx][1],rs[1][cutidx][1]
    m=3 if n==5 else 4
    for commuting,group,row in zip((False,True),(h,k),raw):
        r,s=map(tuple,row["normal_form_generators"])
        if not check_small_group(group,r,s,m,commuting):raise ValueError("small group isomorphism mismatch")
    if len(h)!=len(k) or d==e or d!=tuple([1]*(2*m-4)+[2]) or e!=tuple([1]*(2*m)):
        raise ValueError("not prescribed degree separation")
    # For every sigma∈[2,3], moment of selected group at most degree cubes;
    # other groups have moment at least order. This witnesses same minimizer.
    if max(sum(v**3 for v in ds) for ds in (d,e))>=min(s for i,s in enumerate(sizes) if i!=cutidx):
        raise ValueError("spectral minimizer dominance")
    if set(accepted)!=set(chars):raise ValueError("unused certificate")
    return {"n":n,"ordered_classes":len(states),"component_sizes":[len(c) for c in cs],
       "ordered_cuts":3*len(states),"literal_intersections":len(chars),"witness_indices":ix,"cut":list(CUT[n]),
       "orders":sizes,"degrees_before":list(d),"degrees_after":list(e),
       "order_collisions":{str(o):[list(ds) for ds in sorted(v)] for o,v in sorted(byorder.items()) if len(v)>1},
       "budget_patterns":len(bybudget),"budget_collisions":sum(len(v)>1 for v in bybudget.values())}

def main():
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument("--produce",action="store_true");args=parser.parse_args()
    for n in SEEDS:
        p=Path(f"data/separation-s{n}-v1.json")
        if args.produce:
            d=produce_orbit(n);p.write_text(canonical_json(d)+"\n")
        else:d=json.loads(p.read_text())
        r=replay_orbit(d);r["sha256"]=digest(d);print(json.dumps(r,sort_keys=True),flush=True)

if __name__=="__main__":main()
