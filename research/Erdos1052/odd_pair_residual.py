"""Exact certificate for the reciprocal mass after two deletions at odd v2(n)."""
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod

from odd_binary_sources import path_cap


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def labels(p, q, cutoff):
    """Non-Mersenne labels y = 2^i p^j q^k with y = 2 mod 3."""
    pp = 1
    while 2 * pp <= cutoff:
        u = pp
        while 2 * u <= cutoff:
            y = 2 * u
            while u > 1 and y <= cutoff:
                if y % 3 == 2:
                    yield y
                y *= 2
            u *= q
        pp *= p


def product_bound(p, q, delta, cutoff):
    bases = (p, q)
    unsigned = prod(Fraction(t, t - 1) for t in bases)
    signed = prod(Fraction(t, t - (1 if t % 3 == 1 else -1)) for t in bases)
    remaining = (unsigned + signed / 3) / (1 - delta) - Fraction(4, 3)
    paths = Fraction(224, 125)
    if 7 in bases:
        paths *= Fraction(51, 64)
    for y in labels(p, q, cutoff):
        remaining -= Fraction(2, y)
        if y - 1 not in bases and prime(y - 1):
            paths *= path_cap(y - 1, 3)
    assert 0 <= remaining < 1
    repeated = prod(1 + Fraction(1, t*t) for t in bases) / (1 - delta*delta)
    return Fraction(129, 128) * repeated * paths / (1 - remaining)


def check():
    delta = Fraction(1, 256)
    # All pairs with larger prime at least 86 follow from the Lean one-deletion theorem.
    assert Fraction(1, 64) - Fraction(1, 86) > delta
    small = [p for p in range(7, 86) if prime(p)]
    pairs = [(product_bound(p, q, delta, 65536), p, q) for p, q in combinations(small, 2)]
    worst, p, q = max(pairs)
    assert len(pairs) == 190 and (p, q) == (11, 19)
    assert worst < Fraction(1999, 1000)
    return len(pairs), (p, q)


if __name__ == "__main__":
    n, pair = check()
    print(f"{n} pairs verified. The largest bound occurs at {pair} and is below 1999/1000.")
