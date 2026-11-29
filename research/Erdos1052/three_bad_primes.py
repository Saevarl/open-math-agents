"""Check the five remaining triples in the three-smooth source calculation."""
from fractions import Fraction as Q
from math import gcd, prod
from functools import cache

from three_seven_search import composite
from three_smooth_sources import BINARY, THREE, graph, large_root_loss, path_product


THIRD = (17, 23, 47, 53, 71)


def possible_triples():
    cutoff = 32768
    bad = {p for p in graph(cutoff) if p % 3 == 2}
    live = []
    for q in (11, 17, 23):
        for r in sorted(p for p in bad if q < p <= 401):
            triple = {5,q,r}
            upper = BINARY*THREE*path_product(cutoff, bad-triple, triple|{7})
            if upper >= 2:
                live.append((q,r))
            else:
                assert upper < 2*(1-Q(7,2**70))
    assert live == [(11,r) for r in THIRD]


@cache
def first_successor(t, floor):
    # The remaining vertices are all 1 mod 3. Even the first candidate
    # passing these necessary tests is a lower bound on an actual child.
    k = max(2, (floor+t)//t)
    k += k%2
    while (k*t-1)%3 != 1 or composite(k*t-1):
        k += 2
    return k*t-1


def next_window(floor, available, fixed):
    # Odd parts are squarefree products of available simple parents.
    products = [1]
    for p in available:
        products += [p*u for u in products if p*u <= floor]
    candidates = []
    for u in products:
        shift = (2*floor//u).bit_length()-1
        value = (u << shift)-1
        if floor <= value < 2*floor-1 and value%3 == 1 and value not in fixed and not composite(value):
            candidates.append(value)
    return tuple(sorted(candidates))


def exclude_triple(third, large_exponent=False):
    # 61 is spent on 3^5+1, and 31 is spent on 61+1.
    fixed = {5,7,11,third}
    spent = set() if large_exponent else {31,61}
    fixed.update(spent)
    available = tuple(sorted(fixed-spent))
    ternary_den = 3**64 if large_exponent else 243
    ternary_num = ternary_den+1
    initial_num = prod(p+1 for p in fixed)
    initial_den = prod(fixed)
    scale = 6_000_000_000_000_000
    nodes = 0

    def visit(start, available, num, den, candidates):
        nonlocal nodes
        nodes += 1
        if (num >= 2*den if large_exponent else 244*num >= 486*den):
            return
        floor = candidates[0] if candidates else 2*start-1
        # Cover all unseen Mersenne roots by the whole dyadic tail.
        k = max(3, floor.bit_length())
        mersenne = 2**k-1
        if mersenne in fixed:
            mersenne = 2*mersenne+1
        top = (scale+1)*ternary_num*num*(mersenne+1)
        bottom = scale*2*ternary_den*den*(mersenne-3)
        for t in available:
            first = first_successor(t, floor)
            top *= first+1
            bottom *= first-1
        if top < bottom:
            return
        if not candidates:
            new_start = 2*start-1
            visit(new_start, available, num, den, next_window(new_start, available, fixed))
            return
        p, *rest = candidates
        used = gcd(p+1,den)
        new_available = tuple(t for t in available if (p+1)%t) + (p,)
        visit(start, new_available, num*(p+1), den*p,
              tuple(q for q in rest if gcd(q+1,used)==1))
        visit(start, available, num, den, tuple(rest))

    visit(3, available, initial_num, initial_den, next_window(3, available, fixed))
    return nodes


def verify():
    possible_triples()
    return [exclude_triple(r) for r in THIRD]


def forced_primes(seed):
    from mersenne_one_exception import certified_factors
    present = set()
    todo = [seed]
    while todo:
        for p in certified_factors(todo.pop()):
            if p <= 3:
                continue
            if p in present:
                return None
            present.add(p)
            todo.append(p+1)
    return present


def fourth_bound():
    x = 2**64
    labels = sum(2**i * 3**j <= x+1 for i in range(1,65) for j in range(65))
    lost = large_root_loss(x) + Q(2*labels,x+1)
    # The factor for marked components also permits other repeated primes
    # of total reciprocal mass at most 2^-70 in the large-exponent case.
    assert (1+Q(1,2**128))/((1-lost)*(1-Q(7,2**70))) < 1+Q(1,6_000_000_000_000_000)
    for e, witness in [(7,137),(11,83),(13,617),(19,131)]:
        assert witness in forced_primes(3**e+1)
        assert witness%3 == 2 and witness not in (5,11,*THIRD)
    seven_case = path_product(32768,{11,17,29,41,47},(5,7,23,137,547))
    assert BINARY*Q(2188,2187)*seven_case < 2*(1-Q(7,8192))
    remaining = []
    for a in range(7,128):
        support = forced_primes(2**a+1)
        if support is None:
            continue
        bad = {p for p in support if p<=x and p%3==2}
        remaining.extend((a,r) for r in THIRD if bad <= {5,11,r})
    assert remaining == [(a,r) for a in (7,9) for r in THIRD] + [(21,17)]
    forbidden = {p for p in graph(32768) if p%3==2 and p not in (5,11,17)}
    required = {5,7,17,*forced_primes(2**21+1)}
    assert Q(2**21+1,2**21)*THREE*path_product(32768,forbidden,required)<2
    return [exclude_triple(r,True) for r in THIRD]


if __name__ == '__main__':
    print('Exhausted nodes for thirds', THIRD, verify())
    print('Large ternary exponent', fourth_bound())
