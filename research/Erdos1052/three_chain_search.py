"""Check the uniform abundance gap for three disjoint chains in two_chains.md."""
from fractions import Fraction
from functools import cache
from itertools import count, product
from math import prod

from one_chain_search import is_prime
from two_chain_search import allowed, excludes


@cache
def children(prefix):
    if allowed(2 * prefix - 1):
        return (2 * prefix, 2 * prefix - 1)
    return (2 * prefix,)


def excludes_three(roots, error_factor, depth):
    low = Fraction(prod(p + 1 for p in roots), 2)
    high = low * error_factor
    boxes = [(roots, frozenset(roots))]
    for t in range(depth + 1):
        descendants = []
        lower = low.numerator << (3 * t)
        upper = high.numerator << (3 * t)
        for (u, v, w), used in boxes:
            if u * v * w * low.denominator < lower:
                continue
            if (u - 1) * (v - 1) * (w - 1) * high.denominator > upper:
                continue
            if t == depth:
                return False
            for child in product(children(u), children(v), children(w)):
                fresh = [p for p in child if p % 2]
                if len(fresh) == len(set(fresh)) and used.isdisjoint(fresh):
                    descendants.append((child, used.union(fresh)))
        boxes = descendants
        if not boxes:
            return True
    raise AssertionError("unreachable")


def check():
    cap = 1 + Fraction(1, 2**25)
    pairs = triples = largest_cutoff = 0
    for root, first_bound in ((3, Fraction(16, 9)), (5, Fraction(3, 2))):
        for second in count(root + 2, 2):
            if first_bound * Fraction(second + 1, second - 1)**2 * cap < 2:
                break
            if not is_prime(second):
                continue
            pairs += 1
            low = Fraction((root + 1) * (second + 1), 2)
            for cutoff in (2**k + 1 for k in range(3, 18)):
                high = low * cap * Fraction(cutoff + 1, cutoff - 1)
                if excludes(root, second, low, high, 24):
                    break
            else:
                raise AssertionError(("unresolved tail of third roots", root, second))
            largest_cutoff = max(largest_cutoff, cutoff)
            for third in range(second + 2, cutoff, 2):
                if is_prime(third):
                    triples += 1
                    assert excludes_three((root, second, third), cap, 32), (root, second, third)
    return pairs, triples, largest_cutoff


if __name__ == "__main__":
    print("root pairs, root triples, largest cutoff", check())
