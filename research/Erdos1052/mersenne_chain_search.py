"""Check the gap for any number of Mersenne-rooted chains in mersenne_chains.md."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod

from two_chain_search import allowed


@cache
def possible_prime(n):
    # A prime passes both congruences by Fermat's little theorem.
    return allowed(n) and all(n == b or pow(b, n - 1, n) == 1 for b in (2, 3))


def excludes(roots, low, high, max_depth):
    # The integer endpoints in a box can have different dyadic scales.
    # Products of upper/lower numerators share the denominator 2**depth.
    boxes = [(roots, prod(roots), prod(p - 1 for p in roots), 0, frozenset(roots))]
    visited = deepest = 0
    while boxes:
        cells, upper, lower, depth, used = boxes.pop()
        visited += 1
        if lower * high.denominator > high.numerator << depth:
            continue
        if upper * low.denominator < low.numerator << depth:
            continue
        if depth == max_depth:
            return False, visited, depth
        deepest = max(deepest, depth)
        i = min(range(len(cells)), key=cells.__getitem__)
        old = cells[i]
        for new in (2 * old, 2 * old - 1):
            if new % 2 and (new in used or not possible_prime(new)):
                continue
            child = cells[:i] + (new,) + cells[i + 1:]
            boxes.append((child, upper // old * new, lower // (old - 1) * (new - 1),
                          depth + 1, used.union((new,)) if new % 2 else used))
    return True, visited, deepest


def check():
    roots = tuple(2**k - 1 for k in (2, 3, 5, 7, 13, 17, 19, 31))
    # All k >= 37 together have chain product at most 1/(1 - 2**(-35)).
    tail = 1 / (1 - Fraction(1, 2**35))
    cap = 1 + Fraction(1, 2**30)
    assert cap * tail < 2  # empty selection
    visited = deepest = 0
    for size in range(1, len(roots) + 1):
        for subset in combinations(roots, size):
            low = Fraction(prod(p + 1 for p in subset), 2)
            ok, nodes, depth = excludes(subset, low, low * cap * tail, 160)
            assert ok, subset
            visited += nodes
            deepest = max(deepest, depth)
    return visited, deepest


if __name__ == "__main__":
    print("boxes visited, deepest subdivided box", check())
