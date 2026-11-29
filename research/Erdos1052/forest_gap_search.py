"""Check the repeated-prime reciprocal bound in divisor_paths.md.

The search admits every prime successor of a subset of the current terminals.
Composite numbers that pass the filters only enlarge the search.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod

from mersenne_chain_search import possible_prime

ROOTS = tuple(2**k - 1 for k in (2, 3, 5, 7, 13, 17, 19, 31))
GAP = 1 + Fraction(1, 2**36)
TARGET = 2 / GAP


@cache
def subsets(terminals):
    return [(prod(parents), frozenset(parents))
            for size in range(1, len(terminals) + 1)
            for parents in combinations(terminals, size)]


def next_successor(terminals, cutoff):
    """First arithmetically possible p > cutoff with p+1 = 2^k times a parent product."""
    best = None
    for base, parents in subsets(terminals):
        shift = max(1, (cutoff // base).bit_length())
        p = (base << shift) - 1
        if p <= cutoff:
            p = 2*p + 1
        if best is None or p < best[0]:
            best = p, parents
    return best


def check_subset(roots):
    abundance = prod((Fraction(p + 1, p) for p in roots), start=Fraction(1))
    stack = [(roots, 1, abundance)]
    visited = 0
    while stack:
        terminals, cutoff, current = stack.pop()
        visited += 1
        if current > 2:
            continue
        assert current < TARGET, ("forest in the proposed gap", roots, terminals, cutoff)
        future = prod((1 + Fraction(2, max(cutoff, 2*(p - 1))) for p in terminals),
                      start=Fraction(1))
        if current * future < TARGET:
            continue
        p, parents = next_successor(terminals, cutoff)
        stack.append((terminals, p, current))
        if possible_prime(p):
            updated = tuple(sorted((set(terminals) - parents) | {p}))
            stack.append((updated, p, current * Fraction(p + 1, p)))
    return visited


def check():
    for k in (11, 23, 29, 37, 41, 43, 47, 53, 59):
        m = 2**k - 1
        assert any(pow(b, m - 1, m) != 1 for b in (3, 5, 7, 11))
    nodes = sum(check_subset(roots) for size in range(1, len(ROOTS) + 1)
                for roots in combinations(ROOTS, size))
    H = Fraction(1, 2**39)
    scale = (1 + Fraction(1, 2**38)) / ((1 - 5*H) * (1 - Fraction(1, 2**59)))
    assert scale < GAP and 1 < TARGET
    return nodes


if __name__ == "__main__":
    print("forest states checked", check())
