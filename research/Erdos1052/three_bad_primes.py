"""Check the five remaining triples in the three-smooth source calculation."""
from math import gcd, prod
from functools import cache

from three_seven_search import composite
from three_smooth_sources import BINARY, THREE, graph, path_product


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


def exclude_triple(third):
    # 61 is spent on 3^5+1, and 31 is spent on 61+1.
    fixed = {5,7,11,third,31,61}
    available = tuple(sorted(fixed-{31,61}))
    initial_num = prod(p+1 for p in fixed)
    initial_den = prod(fixed)
    scale = 2**64
    nodes = 0

    def visit(start, available, num, den, candidates):
        nonlocal nodes
        nodes += 1
        if 244*num >= 486*den:
            return
        floor = candidates[0] if candidates else 2*start-1
        # Cover all unseen Mersenne roots by the whole dyadic tail.
        k = max(3, floor.bit_length())
        mersenne = 2**k-1
        if mersenne in fixed:
            mersenne = 2*mersenne+1
        top = (scale+1)*244*num*(mersenne+1)
        bottom = scale*486*den*(mersenne-3)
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


if __name__ == '__main__':
    print('Exhausted nodes for thirds', THIRD, verify())
