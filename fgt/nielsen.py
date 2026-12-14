"""Exact inner Nielsen census, two transpositions and two long cycles.

The ordered testbed is (T,T,C,C); the enlarged testbed includes every
arrangement. Representatives normalize the first long cycle to (0 1 ... n-1)
and minimize over its centralizer. This is a quotient by simultaneous
conjugation, not a census of distinct labeled tuples.
"""
from itertools import combinations, product
from collections import deque
from functools import lru_cache
from fgt.groups import mul, subgroup, balanced_intersections
from fgt.orbit import inverse, move
from math import factorial

def ident(n): return tuple(range(n))
def cycle(n): return tuple(range(1,n))+(0,)
def transpositions(n):
    result=[]
    for i,j in combinations(range(n),2):
        p=list(range(n)); p[i],p[j]=p[j],p[i]
        result.append(tuple(p))
    return tuple(result)

def conjugate(t,q):
    qi=inverse(q)
    return tuple(mul(mul(q,p),qi) for p in t)

def long_cycle(p):
    n=len(p); seen={0}; x=p[0]
    while x not in seen:
        seen.add(x); x=p[x]
    return len(seen)==n and x==0

def normalize(t, *, witness=False):
    n=len(t[0]); c=next(p for p in t if long_cycle(p))
    choices=[]
    for start in range(n):
        q=[0]*n; x=start
        for k in range(n):
            q[x]=k; x=c[x]
        q=tuple(q); choices.append((conjugate(t,q),q))
    r,q=min(choices)
    return (r,q) if witness else r

def word_product(t):
    v=ident(len(t[0]))
    for p in t: v=mul(v,p)
    return v

def pattern(t): return tuple("C" if long_cycle(p) else "T" for p in t)

@lru_cache(maxsize=None)
def generated(t):
    return subgroup(t,len(t[0]))

def enumerate_pattern(n, pat):
    if n not in (5,6) or sorted(pat)!=["C","C","T","T"]:
        raise ValueError("unsupported census")
    cs=[i for i,x in enumerate(pat) if x=="C"]
    ts=[i for i,x in enumerate(pat) if x=="T"]
    S=set()
    for a,b in product(transpositions(n),repeat=2):
        t=[ident(n)]*4; t[cs[0]]=cycle(n); t[ts[0]]=a; t[ts[1]]=b
        u=ident(n); v=ident(n)
        for g in t[:cs[1]]: u=mul(u,g)
        for g in t[cs[1]+1:]: v=mul(v,g)
        t[cs[1]]=mul(inverse(u),inverse(v))
        t=tuple(t)
        if long_cycle(t[cs[1]]) and len(generated(t))==factorial(n):
            assert word_product(t)==ident(n)
            S.add(normalize(t))
    return tuple(sorted(S))

def patterns():
    for c in combinations(range(4),2):
        yield tuple("C" if i in c else "T" for i in range(4))

def invword(word): return tuple(m^1 for m in reversed(word))

FULL_MOVES=tuple((m,) for m in range(6))
# Artin pure braid generators (and their inverses), and the two
# same-class adjacent exchanges on the ordered pattern (T,T,C,C).
def pure_words():
    result=[]
    for i,j in combinations(range(4),2):
        w=tuple(2*k for k in range(j-1,i,-1))
        q=w+(2*i,2*i)+invword(w)
        result.extend([q,invword(q)])
    return tuple(result)
PURE_MOVES=pure_words()
COLORED_MOVES=PURE_MOVES+((0,),(1,),(4,),(5,))

def action(t,word):
    for m in word: t=move(t,m)
    return t

def graph(states,words):
    index={t:i for i,t in enumerate(states)}
    edges=[]
    for t in states:
        row=[]
        for w in words:
            u,q=normalize(action(t,w),witness=True)
            if u not in index:
                raise ValueError("declared state space is not closed")
            row.append((index[u],q))
        edges.append(tuple(row))
    return tuple(edges)

def components(edges):
    left=set(range(len(edges))); result=[]
    while left:
        root=min(left); paths={root:()}; todo=deque([root])
        while todo:
            i=todo.popleft()
            for m,(j,_) in enumerate(edges[i]):
                if j not in paths: paths[j]=paths[i]+(m,); todo.append(j)
        if not set(paths)<=left:
            raise ValueError("directed reachability not a partition")
        left-=set(paths); result.append(paths)
    return tuple(result)

def verify_graph(states,words,edges,certs):
    index={t:i for i,t in enumerate(states)}
    if len(index)!=len(states) or len(edges)!=len(states): return False
    for i,t in enumerate(states):
        if len(edges[i])!=len(words): return False
        for w,(j,q) in zip(words,edges[i]):
            if not 0<=j<len(states) or tuple(sorted(q))!=ident(len(q)): return False
            if conjugate(action(t,w),q)!=states[j]: return False
            if normalize(action(t,w))!=states[j]: return False
    todo=set(index.values())
    for cert in certs:
        if not cert: return False
        root=min(cert)
        if cert[root]!=() or not set(cert)<=todo: return False
        for j,path in cert.items():
            cur=root
            for m in path:
                if not 0<=m<len(words): return False
                cur=edges[cur][m][0]
            if cur!=j or any(k not in cert for k,_ in edges[j]): return False
        todo-=set(cert)
    return not todo

@lru_cache(maxsize=None)
def product_order(a,b):
    if a<=b or b<=a:
        return max(len(a),len(b))
    return len({mul(x,y) for x in a for y in b})

def split_records(t):
    n=len(t[0]); out=[]
    for left in combinations(range(4),2):
        if 0 not in left: continue
        right=tuple(i for i in range(4) if i not in left)
        a=generated(tuple(t[i] for i in left)); b=generated(tuple(t[i] for i in right))
        h=a&b
        # Product-order computed independently from actual elements.
        ab=product_order(a,b)
        assert len(a)*len(b)==ab*len(h)
        out.append((left,a,b,h,ab))
    return out
