"""Check the 1/4096 reciprocal bound after three deletions for odd v2(n)."""
from fractions import Fraction as F
from itertools import combinations
from math import prod

from repeated_support_count import PRIMES, initial_bound, path_cap

DELTA = F(1, 4096)


def odd_product(bases, cutoff):
    known, z = initial_bound(bases, cutoff)
    if 13 in bases and 7 not in bases:
        # 13 cannot follow 7. The next possible successor is at least 55.
        known *= (F(8, 7) * F(56, 54)) / path_cap(7, 3)
    if bases == (11, 17, 19):
        # Both 17 and 19 have exponents divisible by four. For 11, either
        # its exponent is divisible by four or 31 -> 61 is a complete path.
        known *= prod((1 + F(1, q**4)) / (1 + F(1, q*q)) for q in (17, 19))
        known *= max((1 + F(1, 11**4)) / (1 + F(1, 11**2)),
                     F(64, 61) / path_cap(31, 3))
    extra = F(4, 3) * z * DELTA / (1 - DELTA)
    assert extra < 1
    return F(513, 512) * F(4, 3) * known / ((1 - DELTA**2) * (1 - extra))


def check():
    # For a=7, at least three repeated bases leave at most five simple primes.
    # The first five eligible simple-prime lower bounds are 3,7,13,19,25.
    assert F(129, 128)*prod(1+F(1,p) for p in (3,7,13,19,25))*F(50,49)**3 < 2
    # For q >= 274, remove the two smaller primes using the Lean theorem.
    assert F(1, 256)-F(1, 274) > DELTA
    small = [p for p in PRIMES if 7 <= p < 274]
    worst = (F(0), ())
    counts = [0, 0]
    for bases in combinations(small, 3):
        for i, cutoff in enumerate((1024, 524288)):
            value = odd_product(bases, cutoff)
            if value < 2:
                counts[i] += 1
                worst = max(worst, (value, bases))
                break
        else:
            raise ArithmeticError(f"unresolved triple {bases}")
    assert counts[1] == 1 and worst[1] == (11, 17, 19)
    assert worst[0] < F(19999, 10000)
    return counts, worst[1]


if __name__ == "__main__":
    counts, closest = check()
    print(f"Verified {sum(counts)} triples. Cutoff counts {counts}. Closest triple {closest}.")
