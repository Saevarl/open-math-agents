"""Bound the base of a nontrivial prime-power excess, with no exponent cutoff."""

from collections import Counter
from math import gcd

from exterior_gap import choices, rows
from mersenne_one_exception import certified_factors, certify_prime
from raised_forest import component_kind


LIMIT = 2**39


def possible_marks(d):
    """Superset of primes below LIMIT of order 2*d and residue two modulo three."""
    step = 2*d
    # The residue class for k gives p = 1 + 2*d*k congruent to two modulo three.
    first = pow(step, -1, 3)
    return [p for k in range(first, (LIMIT-2)//step+1, 3)
            if (p := step*k+1) % 5 and p % 7 and p % 11 and p % 13
            and pow(2, d, p) == p-1]


def verify_candidates():
    for a in range(1, 16):
        if a % 2 and a >= 11:
            continue
        factors = Counter(certified_factors(2**a+1))
        assert max(p**v for p, v in factors.items()) <= (43 if a % 2 else 257)
    assert pow(2, 68, 354689) == 354688 and pow(2, 8, 354689) != 1
    # Initial witnesses from the factorizations of F_4, ..., F_12. A
    # coprime factor congruent to two suffices as a witness for a mark.
    multiple_marks = {
        9: (2424833, 7455602825647884208337395736200454918783366342657),
        11: (974849, 3560841906445833920513),
        12: (114689, 26017793),
    }
    for t, factors in multiple_marks.items():
        fermat = 2**(2**t)+1
        u, v = factors
        assert gcd(u, v) == 1
        for z in factors:
            assert z % 3 == 2 and fermat % z == 0 and gcd(z, fermat//z) == 1

    witnesses = {4: 65537, 5: 641, 6: 67280421310721, 7: 59649589127497217,
                 8: 1238926361552897, 10: 45592577}
    possible = []
    for t, q in witnesses.items():
        d = 2**t
        assert certify_prime(q) and q % 3 == 2
        assert pow(2, d, q) == q-1 and pow(2, d, q*q) != q*q-1
        if q >= LIMIT:
            continue
        if q >= 654:
            possible.append((t, q))
        if 2*d*q < LIMIT:
            assert not possible_marks(d*q)

    for t in range(13, 38):
        d = 2**t
        for q in possible_marks(d):
            # If this mark were lost before the final order, 2*d*q < LIMIT.
            assert 2*d*q >= LIMIT
            possible.append((t, q))
    assert {4, 5, 6, 7, 8, 9, 10, 11, 12} == set(witnesses) | set(multiple_marks)
    return sorted(possible)


def single_reserve(r):
    """Every possible prefix with a>=16, only r raised, and r raised to any multiplicity."""
    nodes = largest = 0

    def visit(last, free, num, den):
        nonlocal nodes, largest
        nodes += 1
        used_twos = (den & -den).bit_length()-1
        binary = 2**min(512, max(16, used_twos-1))
        left = 2*binary*num
        gap = left-(binary+1)*den
        assert gap > 0
        bound = left*(2*len(free)+27)//gap+1
        assert bound < r**6
        largest = max(largest, bound)
        for d, remain in choices(free, bound):
            while 2*d <= bound+1:
                for x in rows(last, bound, d):
                    if x == r or gcd(x, num) != 1 or 2*num*x <= den*(x+1):
                        continue
                    simple = component_kind(x)
                    if simple is not None:
                        visit(x, remain | {x} if simple else remain, num*x, den*(x+1))
                d *= r

    visit(1, frozenset(), 1, 1)
    return nodes, largest


if __name__ == '__main__':
    candidates = verify_candidates()
    print('Order candidates', candidates, flush=True)
    for t, r in candidates:
        print(t, r, single_reserve(r), flush=True)
