"""Exact finite degree profiles. A degree list is data, not an irrep proof."""
from collections import Counter
from math import prod

def factor(n: int) -> tuple[tuple[int, int], ...]:
    if type(n) is not int or n < 1:
        raise ValueError("positive integer required")
    p, out = 2, []
    while p * p <= n:
        v = 0
        while n % p == 0:
            n //= p
            v += 1
        if v:
            out.append((p, v))
        p += 1
    if n > 1:
        out.append((n, 1))
    return tuple(out)

def profile(degrees: list[int], order: int) -> dict:
    if type(order) is not int or order < 1 or not degrees:
        raise ValueError("positive order and nonempty degree list required")
    out = Counter()
    for d in degrees:
        out[factor(d)] += d*d
    if sum(out.values()) != order:
        raise ValueError("sum of squares does not match order")
    return dict(sorted(out.items()))

def multiply(a: dict, b: dict) -> dict:
    result = Counter()
    for ka, va in a.items():
        for kb, vb in b.items():
            exponents = Counter(dict(ka))
            exponents.update(dict(kb))
            result[tuple(sorted(exponents.items()))] += va * vb
    return dict(sorted(result.items()))

def moment(a: dict, k: int) -> int:
    if type(k) is not int or k < 0:
        raise ValueError("nonnegative integer offset required")
    return sum(v*prod(p**(k*e) for p,e in key) for key,v in a.items())
