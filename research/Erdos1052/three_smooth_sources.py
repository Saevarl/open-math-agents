"""Exact abundancy bounds for simple-prime paths whose roots have 2,3-smooth successors."""
from fractions import Fraction as Q
from functools import cache
from math import isqrt, prod


@cache
def graph(cutoff):
    # Factor p+1, keeping every odd parent other than 3. A repeated simple
    # parent would use two copies of the same prime in the unitary balance.
    least = list(range(cutoff + 2))
    for p in range(2, isqrt(cutoff + 1) + 1):
        if least[p] == p:
            for n in range(p*p, cutoff + 2, p):
                if least[n] == n:
                    least[n] = p
    parents = {}
    for p in range(5, cutoff + 1):
        if least[p] != p:
            continue
        n = p+1
        row = []
        while n > 1:
            t = least[n]
            n //= t
            if t <= 3:
                continue
            if n % t == 0 or t not in parents:
                break
            row.append(t)
        else:
            parents[p] = tuple(row)
    return parents


@cache
def large_root_loss(cutoff):
    # Sum 2/y over y=2^i*3^j > cutoff+1, i>=1, j>=0.
    tail = Q(3)
    y = 2
    while y <= cutoff+1:
        u = y
        while u <= cutoff+1:
            tail -= Q(2,u)
            u *= 3
        y *= 2
    assert 0 < tail < 1
    return tail


def path_product(cutoff, forbidden, required=()):
    parents = graph(cutoff)
    ancestry = {}
    for p, row in parents.items():
        if p in forbidden or any(t not in ancestry for t in row):
            continue
        branches = set()
        for t in row:
            if not branches.isdisjoint(ancestry[t]):
                break
            branches.update(ancestry[t])
        else:
            ancestry[p] = branches | {p}

    spent = {}
    for p in required:
        if p not in ancestry:
            return Q(0)
        for child in ancestry[p]:
            for t in parents[child]:
                if t in spent and spent[t] != child:
                    return Q(0)
                spent[t] = child

    best_child = {}
    root_bounds = []
    for p in reversed(ancestry):
        first_large = max(cutoff+1, 2*p-1)
        beyond = Q(1) if p in spent else Q(first_large+1, first_large-1)
        bound = Q(p+1,p) * max(best_child.get(p,Q(1)), beyond)
        row = parents[p]
        if not row:
            root_bounds.append(bound)
        for t in row:
            if spent.get(t,p) == p:
                best_child[t] = max(best_child.get(t,Q(1)), bound)
    return prod(root_bounds)/(1-large_root_loss(cutoff))


BINARY = Q(129,128)
THREE = Q(244,243)


def verify():
    cutoff = 2**15
    bounds = {}
    for p, upper in [(5,Q(189,100)), (7,Q(399,200))]:
        value = BINARY*THREE*path_product(cutoff,{p})
        assert value < upper, (p, float(value))
        bounds[p] = value
    # At least two bad primes through 23, including 5.
    small = {p for p in graph(cutoff) if p%3 == 2}
    second = BINARY*THREE*path_product(cutoff, {p for p in small if p<=23 and p!=5}, (5,7))
    assert second < 2
    # If the third bad prime exceeds the cutoff below, the second is
    # already known to be 11, 17, or 23.
    third_bounds = {}
    for q in [11,17,23]:
        forbidden = {p for p in small if p<=401 and p not in (5,q)}
        value = BINARY*THREE*path_product(cutoff, forbidden, (5,7,q))
        assert value < 2, (q, float(value))
        third_bounds[q] = value
    from exceptional_mass import base_bound, path_cap, simple_cost
    pure = base_bound(())[0]
    # A simple 3 permits only one bad simple prime. If 5 is missing the
    # cost is largest at 11; from 17 on the elementary cost is smaller.
    coarse17 = Q(18,17)*Q(68,66)
    assert coarse17 <= simple_cost(11) <= simple_cost(5)
    single5 = BINARY*Q(4,3)*pure*simple_cost(11)
    single7 = BINARY*Q(4,3)*(pure/path_cap(7,3))*simple_cost(5)
    for upper, denominator in [(max(bounds[5],single5),1100),
                               (max(bounds[7],single7),1900)]:
        assert upper < 2*(1-Q(7,denominator))
    assert max(second,*third_bounds.values()) < 2*(1-Q(7,3000))
    return bounds, second, third_bounds


if __name__ == '__main__':
    bounds, second, third_bounds = verify()
    for label, value in [*bounds.items(), ('second',second), *third_bounds.items()]:
        print(label, (1000000*value).__ceil__(), '/ 1000000')
