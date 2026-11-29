"""Reciprocal bounds after allowing specified small prime powers in the excess."""

from collections import Counter
from functools import cache
from itertools import product
from math import gcd, lcm, prod

from mersenne_one_exception import certified_factors
from raised_forest import component_kind


@cache
def seed_index(p):
    """p divides 2^a+1 exactly when a is an odd multiple of the returned index."""
    order, residue = 1, 2 % p
    while residue != 1:
        order += 1
        residue = 2*residue % p
    return order//2 if order % 2 == 0 else 0


def seed_patterns(primes):
    indices = [seed_index(p) for p in primes]
    period = lcm(*(2*d for d in indices if d))
    patterns = {tuple(bool(d and a % (2*d) == d) for d in indices) for a in range(period)}
    for flags in sorted(patterns):
        yield {p for p, present in zip(primes, flags) if present}


def choices(free, bound):
    """Odd factors supplied by a subset of previously selected simple components."""
    options = [(1, free)]
    for p in sorted(free):
        options.extend([(d*p, left-{p}) for d, left in options if 2*d*p <= bound+1])
    return options


def rows(last, upper, base):
    value = base * (1 << max(1, (last//base).bit_length()))
    while value <= upper+1:
        if value-1 > last:
            yield value-1
        value *= 2


def check_code(code, seed, *, exact=False, odd_125=False, three_order=None, binary=2**68, cutoff=2**75):
    """Exhaust a seed pattern for a>=68, optionally assuming that the named code is the entire excess."""
    valuations = Counter(certified_factors(code))
    primes = tuple(sorted(valuations))
    capacities = tuple(valuations[p]+int(p not in seed) for p in primes)
    minimum = {p: p**(e+1) for p, e in valuations.items()}
    fixed = {p: minimum[p] for p in primes if p not in seed}
    # A small prime dividing every possible binary successor in this pattern
    # cannot be an odd successor target unless it has a positive excess.
    dead = {q for q in (3, 5, 17, 257) if q not in valuations and
            any(seed_index(p) % (2*seed_index(q)) == seed_index(q) for p in seed)}
    if code == 25 and seed:
        # The component 125 would supply two threes. Thus 25 divides the
        # binary successor, 5 divides a, and 41 divides the binary successor.
        assert seed == {5}
        dead.add(41)
    if exact and code == 81 and seed:
        # a is odd and e_3 = 5+v_3(a). The final case covers every v_3(a)>=4.
        assert three_order in range(5)
        if three_order < 4:
            fixed[3] = 3**(5+three_order)
        for q in set(certified_factors(2**(3**three_order)+1)) - {3}:
            dead.add(q)
    three_from_seed = False
    if exact and code == 85 and 17 in seed:
        fixed[17] = 289
    if exact and code == 125:
        fixed[5] = 625
        if 5 not in seed:
            if odd_125:
                dead.add(3)
            else:
                three_from_seed = True
    pending = list(fixed.values())
    required = set()
    demand = Counter()
    L, T = cutoff, binary
    while pending:
        x = pending.pop()
        if x in required:
            continue
        required.add(x)
        for q, e in Counter(certified_factors(x+1)).items():
            if q == 2:
                continue
            assert q < L
            demand[q] += e
            if q in valuations:
                if demand[q] > capacities[primes.index(q)]:
                    return 0, 0, 0
            elif q in dead or demand[q] > 1:
                return 0, 0, 0
            else:
                pending.append(q)
    mandatory = sorted(required)
    mixed_num = 0 if exact else 2*prod(primes)
    mixed_den = (L-1)*prod(p-1 for p in primes)
    nodes = highest = deepest = 0

    def visit(last, free, left, cursor, num, den, depth):
        nonlocal nodes, highest, deepest
        nodes += 1
        deepest = max(deepest, depth)
        gap = 2*T*num*(mixed_den-mixed_num) - (T+1)*den*mixed_den
        assert gap > 0
        bound = 2*T*num*mixed_den*(2*(len(free)+sum(left))+4)//gap
        highest = max(highest, bound)
        assert bound < 2*L-1
        if cursor < len(mandatory):
            bound = min(bound, mandatory[cursor])
        options = choices(free, bound)
        for used in product(*(range(f+1) for f in left)):
            multiplier = prod(p**v for p, v in zip(primes, used))
            budget = tuple(f-v for f, v in zip(left, used))
            for d, available in options:
                for x in rows(last, bound, d*multiplier):
                    if 2*num*x <= den*(x+1) or gcd(x, num) != 1:
                        continue
                    if any(x % p == 0 and (x < minimum[p] or (p in fixed and x != fixed[p]))
                           for p in primes):
                        continue
                    simple = component_kind(x)
                    if simple is None:
                        continue
                    terminal = three_from_seed and 3 in free and 3 not in available
                    if terminal and x % 8 != 1:
                        continue
                    next_free = available | {x} if simple and x not in dead and not terminal else available
                    advance = cursor < len(mandatory) and x == mandatory[cursor]
                    visit(x, next_free, budget, cursor+advance, num*x, den*(x+1), depth+1)

    visit(1, frozenset(), capacities, 0, 1, 1, 0)
    return nodes, highest, deepest


def unbounded_reserve():
    """Allow every multiplicity at 354689 and an exterior reciprocal sum at most 2^-44."""
    r, L, T = 354689, 2**44, 2**60
    denominator = (r-1)*(L-1)
    nodes = largest = 0

    def visit(last, free, num, den):
        nonlocal nodes, largest
        nodes += 1
        gap = 2*T*num*(denominator-2*r) - (T+1)*den*denominator
        assert gap > 0
        # Inside this cutoff there are at most three powers 1, r, r^2.
        # The larger powers cost at most 3/bound by a geometric sum.
        bound = 2*T*num*denominator*(2*len(free)+15)//gap + 1
        assert bound < min(2*L-1, r**3)
        largest = max(largest, bound)
        for d, remain in choices(free, bound):
            while 2*d <= bound+1:
                for x in rows(last, bound, d):
                    if x == r or gcd(num, x) != 1 or 2*num*x <= den*(x+1):
                        continue
                    simple = component_kind(x)
                    if simple is not None:
                        visit(x, remain | {x} if simple else remain, num*x, den*(x+1))
                d *= r

    visit(1, frozenset(), 1, 1)
    return nodes, largest


def check_range(codes, exact):
    total = highest = deepest = patterns = 0
    for code in codes:
        primes = sorted(set(certified_factors(code)))
        for seed in seed_patterns(primes):
            parities = (False, True) if code == 125 and not seed else (False,)
            orders = range(5) if code == 81 and seed else (None,)
            for odd_125, order in product(parities, orders):
                nodes, bound, depth = check_code(code, seed, exact=exact, odd_125=odd_125,
                                                 three_order=order)
                print(code, sorted(seed), odd_125, order, nodes, bound, depth, flush=True)
                total += nodes
                highest = max(highest, bound)
                deepest = max(deepest, depth)
                patterns += 1
    return patterns, total, highest, deepest


if __name__ == '__main__':
    print('Exterior patterns, states, maximum bound, depth', check_range(range(1, 80, 2), False))
    print('Exact patterns, states, maximum bound, depth', check_range(range(81, 126, 2), True))
    for code, threshold in [(3, 7), (9, 6), (15, 6)]:
        primes = sorted(set(certified_factors(code)))
        checks = [check_code(code, seed, binary=2**threshold, cutoff=1024)
                  for seed in seed_patterns(primes)]
        print('Exterior bound 1/1024', code, threshold, checks)
    print('Unbounded reserve', unbounded_reserve())
