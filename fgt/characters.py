"""Exact finite character-degree certificates from primitive central idempotents.

Producer: class multiplication + Krylov separator + polynomial projectors.
Verifier: reconstruct coefficients by inverse-product counting, and validate all
idempotent, orthogonality, coverage and trace constraints. No GAP, numerical
diagonalization, or character-degree guesses.
"""
from collections import Counter
from functools import lru_cache
from fgt.groups import mul, subgroup
from fgt.orbit import inverse
from fgt.nielsen import ident
from fgt.profile import profile

P=1021
EXPONENT=60
ROOT=110

def field_guard(group):
    if not group or len(group)>=P or any(P%d==0 for d in range(2,P)): return False
    if pow(ROOT,EXPONENT,P)!=1 or any(pow(ROOT,EXPONENT//q,P)==1 for q in (2,3,5)): return False
    n=len(next(iter(group))); e=ident(n)
    if e not in group: return False
    for g in group:
        if tuple(sorted(g))!=e: return False
        if pow_perm(g,EXPONENT)!=e: return False
    return True

def pow_perm(g,k):
    r=ident(len(g))
    while k:
        if k%2: r=mul(r,g)
        g=mul(g,g); k//=2
    return r

@lru_cache(maxsize=None)
def classes(group):
    n=len(next(iter(group))); remaining=set(group); out=[]
    invs={g:inverse(g) for g in group}
    while remaining:
        g=min(remaining)
        c={mul(mul(x,g),invs[x]) for x in group}
        if not c<=remaining: raise ValueError("not a group or class partition")
        out.append(tuple(sorted(c))); remaining-=c
    # Identity is lexicographically first permutation, so class 0 is identity.
    if out[0]!=(ident(n),): raise ValueError("identity class")
    return tuple(out)

def producer_table(group):
    cls=classes(group); table=[]
    for ci in cls:
        row=[]
        for cj in cls:
            counts=Counter(mul(a,b) for a in ci for b in cj)
            coeff=[]
            for c in cls:
                v=counts[c[0]]
                if any(counts[g]!=v for g in c): raise ValueError("noncentral")
                coeff.append(v)
            row.append(tuple(coeff))
        table.append(tuple(row))
    return tuple(table)

def checker_table(group):
    # For each output representative z count a∈Ci with a^-1*z∈Cj.
    cls=classes(group); where={g:i for i,c in enumerate(cls) for g in c}
    k=len(cls); tab=[[[0]*k for _ in cls] for _ in cls]
    for i,ci in enumerate(cls):
        for a in ci:
            ai=inverse(a)
            for r,c in enumerate(cls):
                j=where[mul(ai,c[0])]
                tab[i][j][r]+=1
    return tuple(tuple(tuple(c) for c in row) for row in tab)

def plus(a,b): return tuple((x+y)%P for x,y in zip(a,b))
def scale(a,s): return tuple(s*x%P for x in a)
def one(k): return (1,)+(0,)*(k-1)
def times(a,b,table):
    k=len(table); c=[0]*k
    for i,x in enumerate(a):
        if not x: continue
        for j,y in enumerate(b):
            if not y: continue
            for r,z in enumerate(table[i][j]):
                c[r]=(c[r]+x*y*z)%P
    return tuple(c)

def solve(cols,b):
    k=len(b); a=[[cols[j][i] for j in range(k)]+[b[i]] for i in range(k)]
    for i in range(k):
        pivot=next((j for j in range(i,k) if a[j][i]),None)
        if pivot is None: return None
        a[i],a[pivot]=a[pivot],a[i]
        a[i]=[x*pow(a[i][i],-1,P)%P for x in a[i]]
        for j in range(k):
            if j!=i:
                f=a[j][i]
                a[j]=[(x-f*y)%P for x,y in zip(a[j],a[i])]
    return tuple(row[-1] for row in a)

def produce(group):
    if not field_guard(group): raise ValueError("field guard")
    table=producer_table(group); k=len(table); unit=one(k)
    for t in range(P):
        z=tuple(pow(t,i,P) for i in range(k))
        powers=[unit]
        for _ in range(k): powers.append(times(powers[-1],z,table))
        co=solve(powers[:-1],powers[-1])
        if co is None: continue
        roots=[x for x in range(P) if (pow(x,k,P)-sum(a*pow(x,i,P) for i,a in enumerate(co)))%P==0]
        if len(roots)!=k: continue
        es=[]
        for r in roots:
            e=unit
            for s in roots:
                if s!=r:
                    e=times(e,scale(plus(z,scale(unit,-s)),pow((r-s)%P,-1,P)),table)
            rank=len(group)*e[0]%P
            degree=next((d for d in range(1,len(group)+1) if d*d==rank),None)
            if degree is None: raise ValueError("nonsquare rank")
            es.append((degree,e))
        return {"p":P,"root":ROOT,"exponent":EXPONENT,"order":len(group),
                "classes":[[list(g) for g in c] for c in classes(group)],
                "blocks":[[d,list(e)] for d,e in sorted(es)]}
    raise ValueError("no splitting separator")

def verify(group,certificate):
    # This function is intentionally independent of the separator search.
    try:
        n=len(next(iter(group)))
        if not field_guard(group) or subgroup(group,n)!=group: return None
        if (certificate["p"],certificate["root"],certificate["exponent"],certificate["order"])!=(P,ROOT,EXPONENT,len(group)): return None
        cls=classes(group)
        if certificate["classes"]!=[[list(g) for g in c] for c in cls]: return None
        tab=checker_table(group); k=len(tab)
        blocks=certificate["blocks"]
        if len(blocks)!=k: return None
        total=(0,)*k; previous=[]; degrees=[]
        for d,e in blocks:
            if type(d) is not int or d<=0 or len(e)!=k or any(type(a) is not int or not 0<=a<P for a in e): return None
            e=tuple(e)
            rank=len(group)*e[0]%P
            if d*d!=rank or not 1<=rank<=len(group): return None
            if times(e,e,tab)!=e or any(any(times(e,f,tab)) for f in previous): return None
            previous.append(e); degrees.append(d); total=plus(total,e)
        if total!=one(k) or sum(d*d for d in degrees)!=len(group): return None
        return profile(degrees,len(group))
    except (KeyError,TypeError,ValueError,StopIteration,IndexError): return None
