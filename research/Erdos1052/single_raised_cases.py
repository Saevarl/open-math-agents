"""Exhaust small binary exponents and restrict the base of prime-power excess."""

from collections import Counter
from math import gcd, isqrt

from exterior_gap import choices, rows
from mersenne_one_exception import certified_factors
from raised_forest import component_kind


def twos(n):
    return (n & -n).bit_length() - 1


def next_bound(r, left, gap, free_count):
    """At cutoff b each of the powers r^j <= b costs at most 4/b."""
    assert gap > 0
    count = 1
    while True:
        bound = left * (2*free_count + 4*count + 3) // gap + 1
        if r**count > bound:
            return bound
        count += 1


def successors(last, free, bound, r):
    for base, unused in choices(free, bound):
        while 2*base <= bound + 1:
            for x in rows(last, bound, base):
                yield x, unused
            base *= r


def reachable(a):
    """Until the first raised base all reached components have their default powers."""
    seed = Counter(certified_factors(2**a + 1))
    pending = list(seed)
    seen = set()
    while pending:
        p = pending.pop()
        if p in seen:
            continue
        seen.add(p)
        successor = p**max(1, seed[p]) + 1
        pending.extend(q for q in certified_factors(successor) if q != 2)
    return seen


def fixed_exponent(a, r):
    seed = Counter(certified_factors(2**a + 1))
    fixed = {p**e for p, e in seed.items() if p != r}
    required = set()
    pending = list(fixed)
    demanded = set()
    while pending:
        x = pending.pop()
        if x in required:
            continue
        required.add(x)
        for q in certified_factors(x + 1):
            if q in (2, r):
                continue
            if q in seed or q in demanded:
                return 0, []
            pending.append(q)
            demanded.add(q)

    mandatory = sorted(required)
    minimum = r**(max(1, seed[r]) + 1)
    binary = 2**a
    nodes = 0
    hits = []

    def visit(last, free, num, den, cursor):
        nonlocal nodes
        nodes += 1
        left = 2*binary*num
        gap = left - (binary+1)*den
        weight = twos(den)
        raised = num % minimum == 0
        remaining = len(mandatory) - cursor
        if gap == 0 and weight == a+1 and remaining == 0 and raised:
            hits.append(num*binary)
        if gap <= 0 or weight >= a+1 or weight + remaining + int(not raised) > a+1:
            return
        bound = next_bound(r, left, gap, len(free))
        if remaining:
            bound = min(bound, mandatory[cursor])
        for x, unused in successors(last, free, bound, r):
            if gcd(x, num) != 1 or weight + twos(x+1) > a+1:
                continue
            if x % r == 0:
                base = x
                while base % r == 0:
                    base //= r
                if base != 1 or x < minimum:
                    continue
                simple = False
            elif x in fixed:
                simple = False
            else:
                if x in seed or component_kind(x) is not True:
                    continue
                simple = True
            advance = remaining > 0 and mandatory[cursor] == x
            visit(x, unused | {x} if simple else unused, num*x, den*(x+1), cursor+advance)

    visit(1, frozenset(), 1, 1, 0)
    return nodes, hits


def high_exponent(r, t, *, omit_simple_three=False):
    """For even a the seed supplies three. t=4 includes every multiple of sixteen."""
    step = 2**t
    known_seed = {0: 3, 1: 5, 2: 17, 3: 257}.get(t)
    nodes = 0
    hits = []

    def visit(last, free, num, den):
        nonlocal nodes
        nodes += 1
        quotient, rem = divmod(den, 2*num-den)
        if rem == 0 and quotient & (quotient-1) == 0 and num % (r*r) == 0:
            a = quotient.bit_length()-1
            in_class = a % step == 0 if t == 4 else a % (2*step) == step
            if a >= 16 and in_class:
                hits.append((a, num))

        # Every proper extension has 2^a > D/(2N-D) and a >= v_2(D)-1.
        lower = max(16, twos(den)-1, quotient.bit_length())
        lower += (-lower) % step if t == 4 else (step-lower) % (2*step)
        binary = 2**lower
        left = 2*binary*num
        bound = next_bound(r, left, left-(binary+1)*den, len(free))
        for x, unused in successors(last, free, bound, r):
            if x == 3 and omit_simple_three:
                continue
            if x == r or gcd(x, num) != 1 or 2*num*x <= den*(x+1):
                continue
            supplies_three = (x+1) % 3 == 0
            if supplies_three and (t == 0 or x % (2*step) != 1):
                continue
            simple = component_kind(x)
            if simple is None:
                continue
            if t and not simple and x % r and x % (2*step) != 1:
                continue
            available = simple and x != known_seed and not supplies_three
            visit(x, unused | {x} if available else unused, num*x, den*(x+1))

    visit(1, frozenset(), 1, 1)
    return nodes, hits


if __name__ == '__main__':
    small_nodes = 0
    small_hits = []
    for a in range(1, 16):
        for r in sorted(reachable(a)):
            states, hits = fixed_exponent(a, r)
            small_nodes += states
            small_hits.extend(hits)
    assert small_hits == [90]
    print('Small exponents', small_nodes, small_hits)

    remaining = {3, 5, 11, 17, 19, 23, 41, 53, 257, 641}
    totals = [0]*5
    for r in range(5, 654, 2):
        if any(r % d == 0 for d in range(3, isqrt(r)+1, 2)):
            continue
        for t in range(5):
            if t == 0 and (r == 5 or r >= 60):
                continue
            if t and r in remaining:
                continue
            states, hits = high_exponent(r, t)
            assert not hits, (r, t, hits)
            totals[t] += states
    print('Odd, twice odd, four times odd, eight times odd, divisible by sixteen', totals)

    states, hits = high_exponent(5, 0, omit_simple_three=True)
    assert not hits
    print('Odd exponent, only five raised, no simple three', states)
