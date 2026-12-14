"""Finite Hurwitz orbits with independent path/closure acceptance."""
from collections import deque
from fgt.groups import mul

def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))

def move(t,m):
    if not 0 <= m < 2*(len(t)-1):
        raise ValueError("invalid move")
    i=m//2; a,b=t[i:i+2]
    pair=(b,mul(mul(inverse(b),a),b)) if m%2==0 else (mul(mul(a,b),inverse(a)),a)
    return t[:i]+pair+t[i+2:]

def walk(t,path):
    for m in path:
        if type(m) is not int:
            raise ValueError("invalid move type")
        t=move(t,m)
    return t

def validate_tuple(t):
    if not t or not t[0]:
        raise ValueError("empty tuple or carrier")
    n=len(t[0])
    if any(type(x) is not int for p in t for x in p) or any(tuple(sorted(p)) != tuple(range(n)) for p in t):
        raise ValueError("invalid permutation")

def produce(seed,cap):
    """Return complete path map or explicit inconclusive status."""
    validate_tuple(seed)
    if type(cap) is not int or cap<1:
        raise ValueError("positive cap required")
    paths={seed:()}; queue=deque([seed])
    while queue:
        t=queue.popleft()
        for m in range(2*(len(t)-1)):
            u=move(t,m)
            if u not in paths:
                if len(paths)==cap:
                    return "inconclusive", paths
                paths[u]=paths[t]+(m,)
                queue.append(u)
    return "candidate",paths

def verify(seed, paths):
    """Reject an incomplete or forged path map. Do not trust producer status."""
    validate_tuple(seed)
    if seed not in paths:
        return False
    for t,path in paths.items():
        try:
            if walk(seed,path)!=t:
                return False
            if any(move(t,m) not in paths for m in range(2*(len(t)-1))):
                return False
        except (ValueError,TypeError,IndexError):
            return False
    return True
