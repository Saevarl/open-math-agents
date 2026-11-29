"""Classify Mersenne-rooted chains with one proper odd prime-power exception.

The small-exponent check uses GNU factor to propose factorizations. Every
factorization and every prime in it receives an independent arithmetic check.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt, prod
import subprocess

from mersenne_chain_search import excludes
from one_chain_search import is_prime


@cache
def certified_factors(n):
    if n == 1:
        return ()
    result = subprocess.check_output(["factor", str(n)], text=True)
    factors = tuple(int(s) for s in result.split(":")[1].split())
    assert prod(factors) == n and all(certify_prime(p) for p in factors)
    return factors


@cache
def certify_prime(p):
    if p == 2:
        return True
    if p < 2 or p % 2 == 0:
        return False
    divisors = set(certified_factors(p - 1))
    # A unit of order p-1 proves p prime. An invalid or insufficient
    # factor proposal halts the replay.
    return any(pow(g, p - 1, p) == 1 and all(pow(g, (p - 1)//q, p) != 1 for q in divisors)
               for g in range(2, min(p, 1000)))


def odd_part(n):
    return n // (n & -n)


def check_small():
    pairs = 0
    survivors = []
    for a in range(1, 65):
        seed = 2**a + 1
        for base, exponent in Counter(certified_factors(seed)).items():
            for e in range(2, exponent + 1):
                q = base**e
                pairs += 1
                ends = certified_factors((seed // q) * odd_part(q + 1))
                if len(set(ends)) != len(ends):
                    continue
                seen = set()
                valid = True
                for p in ends:
                    while p != 1:
                        if p == base or p in seen or not certify_prime(p):
                            valid = False
                            break
                        seen.add(p)
                        p = odd_part(p + 1)
                    if not valid:
                        break
                if valid and prod(p + 1 for p in seen) * (q + 1) * seed == 2**(a+1) * q * prod(seen):
                    survivors.append((a, q, seen))
    return pairs, survivors


def check_large():
    bound = 2**31
    cap = 1 + Fraction(1, 2**65)
    assert cap * (1 + Fraction(1, bound)) <= 1 + Fraction(1, 2**30)
    for k in (37, 41, 43, 47, 53, 59):
        m = 2**k - 1
        assert any(pow(b, m - 1, m) != 1 for b in (3, 5, 7, 11))
    tail = 1 / (1 - Fraction(1, 2**59))  # all k >= 61
    assert cap * tail * Fraction(10, 9) < 2
    roots = tuple(2**k - 1 for k in (2, 3, 5, 7, 13, 17, 19, 31))
    powers = []
    for p in range(3, isqrt(bound) + 1, 2):
        if is_prime(p):
            q = p*p
            while q < bound:
                powers.append((q, p))
                q *= p
    powers.sort()
    intervals = 0
    for size in range(1, len(roots) + 1):
        for subset in combinations(roots, size):
            candidates = [q for q, p in powers if p not in subset]
            base = Fraction(prod(r + 1 for r in subset), 2)
            stack = [(0, len(candidates) - 1)]
            while stack:
                first, last = stack.pop()
                low = base * (1 + Fraction(1, candidates[last]))
                high = base * (1 + Fraction(1, candidates[first])) * cap * tail
                intervals += 1
                ok, _, _ = excludes(subset, low, high, 420)
                if ok:
                    continue
                assert first < last, ("unresolved", subset, candidates[first])
                middle = (first + last)//2
                stack.extend(((first, middle), (middle + 1, last)))
    return len(powers), intervals


if __name__ == "__main__":
    pairs, survivors = check_small()
    assert not survivors, survivors
    print("small exponent pairs checked", pairs)
    print("proper odd powers and intervals in the high exponent check", check_large())
