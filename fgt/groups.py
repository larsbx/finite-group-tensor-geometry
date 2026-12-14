"""Small permutation groups and exact intersection-factorization replay.

Permutations act on {0,...,n-1}; multiplication is composition.
The enumerator is deliberately bounded by its caller's ambient S_n.
"""
from itertools import permutations, product, combinations

def mul(a, b):
    return tuple(a[b[i]] for i in range(len(a)))

def subgroup(generators, n):
    ident = tuple(range(n))
    gens = tuple(generators)
    seen, todo = {ident}, [ident]
    while todo:
        a = todo.pop()
        for b in gens:
            c = mul(a, b)
            if c not in seen:
                todo.append(c)
                seen.add(c)
    return frozenset(seen)

def subgroups(n):
    """Exhaustive subgroup traversal; only n≤4 is a promised replay scope."""
    if not 1 <= n <= 4:
        raise ValueError("exhaustive bound is n≤4")
    ambient = tuple(permutations(range(n)))
    one = subgroup((), n)
    seen, todo = {one}, [one]
    while todo:
        a = todo.pop()
        for g in ambient:
            if g not in a:
                b = subgroup((*a,g), n)
                if b not in seen:
                    seen.add(b)
                    todo.append(b)
    return sorted(seen, key=lambda x:(len(x),sorted(x)))

def reps(group, h, *, left):
    remaining, r = set(group), []
    while remaining:
        a = min(remaining)
        r.append(a)
        coset = {mul(a,x) if left else mul(x,a) for x in h}
        if not coset <= remaining:
            raise AssertionError("cosets fail partition")
        remaining -= coset
    return r

def replay(a,b):
    """Replay complete coordinate bijections and each nonzero coefficient."""
    h = a & b
    i,j = reps(a,h,left=True),reps(b,h,left=False)
    aa = {(u,x):mul(p,x) for u,p in enumerate(i) for x in h}
    bb = {(x,v):mul(x,q) for v,q in enumerate(j) for x in h}
    cc = {(u,x,v):mul(mul(p,x),q) for u,p in enumerate(i)
          for x in h for v,q in enumerate(j)}
    assert set(aa.values()) == a and len(aa)==len(a)
    assert set(bb.values()) == b and len(bb)==len(b)
    ab = {mul(x,y) for x in a for y in b}
    assert set(cc.values()) == ab and len(cc)==len(ab)
    fibers = {z:[] for z in ab}
    for (u,x), ax in aa.items():
        for (y,v), by in bb.items():
            z = mul(ax,by)
            assert z == cc[u,mul(x,y),v]
            fibers[z].append((ax,by))
    for pairs in fibers.values():
        assert len(pairs)==len(h)
        assert len({x for x,y in pairs})==len(h)
        assert len({y for x,y in pairs})==len(h)
    return len(h),len(ab)

def balanced_intersections(t):
    """All balanced bipartitions modulo complement. No Hurwitz invariance asserted."""
    # n determined only after checking the input
    if not t or len(t)%2:
        raise ValueError("nonempty even tuple required")
    n = len(t[0])
    for left in combinations(range(len(t)),len(t)//2):
        if 0 not in left:
            continue
        right = [i for i in range(len(t)) if i not in left]
        yield left, subgroup((t[i] for i in left),n) & subgroup((t[i] for i in right),n)
