"""Check the one-chain classification with up to three exceptional odd components.

Run python3 one_chain_search.py. The search uses only necessary conditions for
a normalized prime-chain endpoint. Any surviving candidate needs a separate
chain check. See one_chain.md for the proof that the search is exhaustive.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod


@cache
def prime_factors(number):
    """Return prime divisors with their multiplicities by exact trial division."""
    factors = {}
    divisor = 2
    while divisor * divisor <= number:
        while number % divisor == 0:
            factors[divisor] = factors.get(divisor, 0) + 1
            number //= divisor
        divisor += 1 if divisor == 2 else 2
    if number > 1:
        factors[number] = 1
    return factors


def is_prime(number):
    return number > 1 and number in prime_factors(number)


def next_component_bound(root, value, slots):
    """Bound the smallest additional component, odd or binary, in a solution."""
    if value >= root:
        return 0
    if value < root - 1:
        scale, ceiling = value, root - 1
    else:
        scale = value
        while True:
            ceiling = scale.numerator // scale.denominator + 1
            if ceiling % 2 and not is_prime(ceiling):
                break
            scale *= 2

    def excluded(component):
        return (scale.numerator * (component + 1) ** slots
                <= scale.denominator * ceiling * component ** slots)

    high = 1
    while not excluded(high):
        high *= 2
    low = 0
    while high - low > 1:
        middle = (low + high) // 2
        if excluded(middle):
            high = middle
        else:
            low = middle
    return low


def odd_candidates(previous, bound, slots, numerator):
    if slots == 1:
        # The reduced endpoint must be dyadic. Its last odd component Q
        # divides the current numerator, since gcd(Q, Q+1) = 1.
        factors = prime_factors(numerator)
        for p, exponent in factors.items():
            if p > 2:
                for e in range(1, exponent + 1):
                    q = p ** e
                    if previous < q <= bound:
                        yield q, p
        return
    first = max(3, previous + 1 + previous % 2)
    for q in range(first, bound + 1, 2):
        factors = prime_factors(q)
        if len(factors) == 1:
            yield q, next(iter(factors))


def search(exception_limit, min_exponent=8):
    if exception_limit not in (1, 2, 3):
        raise ValueError("the implemented root bound covers one to three odd exceptions")
    # The distinct odd bases give the largest possible factors at the
    # first exception_limit odd primes, all with exponent one.
    max_exceptions = prod((Fraction(p + 1, p) for p in (3, 5, 7)[:exception_limit]),
                          start=Fraction(1))
    target = Fraction(2 * 2**min_exponent, 2**min_exponent + 1)
    assert max_exceptions < target
    root_cap = (target + max_exceptions) / (target - max_exceptions)
    candidates = []
    visits = Counter()

    def visit(root, value, odd_bases, binary, previous):
        visits[len(odd_bases), binary] += 1
        if binary and root - 1 < value <= root:
            d = value.denominator
            if d & (d - 1) == 0 and is_prime(value.numerator):
                candidates.append((root, value, odd_bases))

        slots = exception_limit - len(odd_bases) + int(not binary)
        if slots == 0:
            return
        bound = next_component_bound(root, value, slots)
        if not binary:
            q = 2 ** max(min_exponent, previous.bit_length())
            while q <= bound:
                visit(root, value * Fraction(q + 1, q), odd_bases, True, q)
                q *= 2
        if len(odd_bases) < exception_limit:
            for q, p in odd_candidates(previous, bound, slots, value.numerator):
                if p != root and p not in odd_bases:
                    visit(root, value * Fraction(q + 1, q), odd_bases + (p,), binary, q)

    for root in range(3, 1 + root_cap.numerator // root_cap.denominator, 2):
        if is_prime(root):
            visit(root, Fraction(root + 1, 2), (), False, 1)
    return candidates, sum(visits.values())


if __name__ == "__main__":
    for h in (1, 2, 3):
        survivors, nodes = search(h)
        print(f"h={h}  states={nodes}  endpoint candidates={len(survivors)}")
        assert not survivors, survivors
