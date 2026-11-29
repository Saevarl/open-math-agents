"""Exclude two prime chains and a single proper odd prime-power exception at a >= 8.

Run python3 two_chain_search.py. Each box uses inclusive endpoints and exact
integer comparisons. The only rejected dyadic prefixes are odd composites
with an explicit proper divisor below 500.
"""
from fractions import Fraction
from functools import cache

from one_chain_search import is_prime, prime_factors


@cache
def allowed(prefix):
    return prefix % 2 == 0 or all(prefix == d or prefix % d for d in range(3, 500, 2))


def excludes(root, second, low, high, depth):
    """Test if every admissible pair of intervals misses [low, high]."""
    boxes = [(root, second)]
    for bit in range(depth + 1):
        descendants = []
        floor_scaled = low.numerator << (2 * bit)
        ceil_scaled = high.numerator << (2 * bit)
        for x, y in boxes:
            if x * y * low.denominator < floor_scaled:
                continue
            if (x - 1) * (y - 1) * high.denominator > ceil_scaled:
                continue
            if bit == depth:
                return False
            for left in (2 * x, 2 * x - 1):
                if allowed(left):
                    for right in (2 * y, 2 * y - 1):
                        if allowed(right):
                            descendants.append((left, right))
        boxes = descendants
        if not boxes:
            return True
    raise AssertionError("unreachable")


def binary_factor(exponent):
    return 1 + Fraction(1, 2 ** exponent)


def root_pairs():
    target = Fraction(512, 257)
    # Include one proper odd power with factor at most 10/9 in both bounds.
    for root, cap in ((3, Fraction(160, 81)), (5, Fraction(5, 3))):
        max_second = (target + cap) / (target - cap)
        for second in range(root + 2, 1 + int(max_second), 2):
            if is_prime(second):
                yield root, second


def check():
    large_ranges = small_powers = refinements = 0
    largest_cutoffs = {}
    for root, second in root_pairs():
        base = Fraction((root + 1) * (second + 1), 2)
        for exponent in range(8, 13):
            low = Fraction(1) if exponent == 12 else binary_factor(exponent)
            high = binary_factor(exponent)
            # The final band includes every exponent at least 12.
            for cutoff in (2 ** k + 1 for k in range(3, 17)):
                if excludes(root, second, base * low, base * high * (1 + Fraction(1, cutoff)), 18):
                    break
            else:
                raise AssertionError(("unresolved tail of odd powers", root, second, exponent))
            large_ranges += 1
            largest_cutoffs[exponent] = max(largest_cutoffs.get(exponent, 0), cutoff)
            for q in range(9, cutoff, 2):
                factors = prime_factors(q)
                if len(factors) != 1:
                    continue
                p, e = next(iter(factors.items()))
                if e < 2 or p in (root, second):
                    continue
                d = base * (1 + Fraction(1, q))
                small_powers += 1
                if excludes(root, second, d * low, d * high, 20):
                    continue
                if exponent != 12:
                    raise AssertionError(("unresolved fixed exponent", root, second, q, exponent))
                refinements += 1
                for a in range(12, 23):
                    point = d * binary_factor(a)
                    assert excludes(root, second, point, point, 25), (root, second, q, a)
                assert excludes(root, second, d, d * binary_factor(23), 25), (root, second, q)
    return large_ranges, small_powers, refinements, largest_cutoffs


if __name__ == "__main__":
    print("large-power bands, smaller powers across bands, refined bands, maximum cutoffs by exponent band", check())
