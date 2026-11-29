"""Check the forest outside raised roots and classify prime-power excess through a=195."""
from collections import Counter
from math import prod

from excess_product import seed_factors
from mersenne_one_exception import certified_factors
from single_raised_cases import fixed_exponent, twos


def external_supply(a, raised):
    """Return the external prime valuations and remaining binary weight of a feasible cut."""
    assert a > 0 and raised
    seed = Counter(seed_factors(a))
    valuation = Counter({p: seed[p] for p in raised})
    components = {p: p**e for p, e in seed.items() if p not in raised}
    pending = list(components)
    weight = 0
    while pending:
        successor = components[pending.pop()] + 1
        binary_weight = twos(successor)
        weight += binary_weight
        for q in certified_factors(successor >> binary_weight):
            if q in raised:
                valuation[q] += 1
            elif q in components:
                return None
            else:
                components[q] = q
                pending.append(q)
        if weight + len(pending) + len(raised) > a+1:
            return None
    denominator = prod(p**e for p, e in valuation.items())
    remaining = a+1-weight
    if denominator == 1 or remaining != denominator.bit_length():
        return None
    return valuation, remaining


def check_solution(n, a, r):
    factors = Counter(certified_factors(n))
    assert factors[2] == a and prod(p**e+1 for p, e in factors.items()) == 2*n
    seed = Counter(seed_factors(a))
    excess = {p: e-max(1, seed[p]) for p, e in factors.items()
              if p != 2 and e > max(1, seed[p])}
    assert set(excess) == {r}
    return r**excess[r]


if __name__ == '__main__':
    pairs = remaining = states = 0
    solutions = []
    for a in range(1, 196):
        bases = (3, 5) if a % 2 else (3, 5, 11, 17, 19, 23, 41, 53, 257, 641)
        for r in bases:
            pairs += 1
            if external_supply(a, {r}) is None:
                continue
            remaining += 1
            nodes, hits = fixed_exponent(a, r)
            states += nodes
            solutions.extend((n, a, check_solution(n, a, r)) for n in hits)
    assert (pairs, remaining, states) == (1166, 28, 134660)
    assert solutions == [(90, 1, 3), (146361946186458562560000, 18, 125)]
    print('Pairs, feasible cuts, completion states', pairs, remaining, states)
    print('Number, binary exponent, excess', solutions)
