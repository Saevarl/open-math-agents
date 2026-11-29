"""Rational certificate after deleting any one nonterminal residual prime."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import gcd, prod

from five_residual_bases import order_level
from smooth_support import primes_up_to
from two_residual_bases import prime_base

SMALL = (3, 7, 31, 127, 8191)
CUTOFF = 2**14
ROW_LIMIT = 2**22
OUTSIDE = F(1, CUTOFF) + F(9, 5*(CUTOFF-1))
TERMINAL_TAIL = F(1, 32768)


def subsets(xs):
    for k in range(len(xs)+1):
        yield from combinations(xs, k)


def odd_part(n):
    return n // (n & -n)


def core_gap(p, e):
    small = SMALL
    x = p**e
    odd = odd_part(x+1)
    forced = tuple(q for q in small if odd % q == 0)
    assert odd > 1 and prod(forced) == odd
    optional = tuple(q for q in small if q not in forced and q != p)
    best = F(0)

    def assign(tokens, groups, ratio, pure_three):
        nonlocal best
        if not tokens:
            for y in groups:
                ratio *= F(y, y-1)
            if ratio < 2:
                best = max(best, ratio)
            if pure_three and ratio*4 < 6:
                best = max(best, ratio*4/3)
            return
        q, *rest = tokens
        assign(rest, groups, ratio, pure_three)
        for d in (2, 4):
            assign(rest, groups + [d*q], ratio, pure_three)
        for i in range(len(groups)):
            updated = groups.copy()
            updated[i] *= q
            assign(rest, updated, ratio, pure_three)

    for k in range(len(optional)+1):
        for chosen in combinations(optional, k):
            terminals = forced + chosen
            ratio = F(x+1, x)
            for q in terminals:
                ratio *= F(q+1, q)
            # The p row has already consumed every forced terminal.
            assign([p]*e + list(chosen), [], ratio, p != 3 and 3 not in terminals)
    return 1/best - F(1, 2)


def unitary_sum(n):
    result = 1
    d = 2
    while d*d <= n:
        power = 1
        while n % d == 0:
            n //= d
            power *= d
        if power > 1:
            result *= power+1
        d = 3 if d == 2 else d+2
    return result*(n+1) if n > 1 else result


def small_solutions(p, e):
    answers = []
    for a in range(1, 11):
        B = (1 << a)+1
        seed_part = B
        valuation = 0
        while seed_part % p == 0:
            seed_part //= p
            valuation += 1
        if valuation >= e:
            continue
        for k in range(5):
            for terminals in combinations((3, 7, 31, 127), k):
                leaves = prod(terminals)
                if p in terminals or gcd(B, leaves) != 1:
                    continue
                n = (1 << a)*seed_part*p**e*leaves
                odd_rows = unitary_sum(seed_part)*(p**e+1)*prod(q+1 for q in terminals)
                if B*odd_rows == 2*n:
                    answers.append(n)
    return answers


@cache
def seed_base(y):
    return prime_base(y-1, False)


def feasible_seed_rows(p, leaves):
    rows = []
    for mask in range(2**len(leaves)):
        u = prod(q for i, q in enumerate(leaves) if mask & (1 << i))
        for multiplier in (2, 4):
            y = multiplier*u
            while y <= ROW_LIMIT:
                r = seed_base(y)
                if r and r != p and r not in leaves:
                    level = order_level(r)[0]
                    if level > 0:
                        rows.append((y, mask, r, level))
                y *= p
    return rows


def large_component(p):
    visits = 0
    for leaves in subsets(tuple(q for q in SMALL if q != p)):
        v = prod((F(q, q+1) for q in leaves), start=F(1))
        cutoff_loss = F(2*2**len(leaves)*p, (p-1)*ROW_LIMIT)
        margin = F(1,4096) + F(1,CUTOFF) + OUTSIDE + TERMINAL_TAIL + cutoff_loss
        ceiling = F(1,2) + margin
        rows = feasible_seed_rows(p, leaves)
        for level in {r[3] for r in rows} | {1}:
            options = sorted((y, mask, r) for y, mask, r, l in rows if l == level)
            suffix = [F(0)]*(len(options)+1)
            for i in reversed(range(len(options))):
                suffix[i] = suffix[i+1]+F(1,options[i][0])

            def certify(i, value, used, bases):
                nonlocal visits
                visits += 1
                if value <= F(1,2) or value > ceiling+suffix[i]:
                    return
                if value <= ceiling:
                    raise AssertionError((p, leaves, level, value, bases))
                y, mask, r = options[i]
                if not (mask & used) and r not in bases:
                    certify(i+1, value*F(y-1,y), used | mask, bases+(r,))
                certify(i+1, value, used, bases)

            certify(0, v, 0, ())
    return visits


def small_binary_gap():
    seed_components = [(3,), (5,), (9,), (17,), (3,11), (5,13), (3,43),
                       (257,), (27,19), (25,41)]
    best = 1
    for a, powers in enumerate(seed_components, 1):
        B = 2**a+1
        assert prod(powers) == B
        assert len({prime_base(x, False) for x in powers}) == len(powers)
        assert all(prime_base(x, False) for x in powers)
        target = F(B,2**(a+1))
        for skip in range(-1, len(powers)):
            retained = prod((F(x,x+1) for i,x in enumerate(powers) if i!=skip), start=F(1))
            for leaves in subsets(SMALL[:4]):
                if gcd(prod(leaves), B) == 1:
                    v = retained*prod((F(q,q+1) for q in leaves), start=F(1))
                    if v > target:
                        best = min(best, v-target)
    return best


def verify():
    assert F(1,CUTOFF) + F(1,CUTOFF) == F(1,8192)
    binary_gap = small_binary_gap()
    assert binary_gap > F(2,CUTOFF)
    root_count = visits = 0
    gaps = {}
    for p in primes_up_to(CUTOFF-1)[1:]:
        root_count += 1
        visits += large_component(p)
        x, e = p, 1
        while x < CUTOFF:
            odd = odd_part(x+1)
            if odd > 1 and prod(q for q in SMALL if odd % q == 0) == odd:
                gaps[p,e] = core_gap(p,e)
                assert not small_solutions(p,e)
            x, e = p*x, e+1
    least = min((gap, root) for root, gap in gaps.items())
    assert least[0] > F(1,4096) + TERMINAL_TAIL + OUTSIDE
    print("Large-component prime bases and search nodes:", root_count, visits)
    print("Small-component pairs and minimum gap:", len(gaps), least)
    print("Small binary exponent gap:", binary_gap)


if __name__ == "__main__":
    verify()
