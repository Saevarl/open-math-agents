"""Enumerate unitary perfect numbers up to a value bound by forcing a missing prime."""
from functools import lru_cache
from math import gcd
from mersenne_one_exception import certified_factors
from smooth_support import primes_up_to

TRIAL = primes_up_to(1000)[1:]


@lru_cache(maxsize=65536)
def forced_prime(v):
    for p in TRIAL:
        if v % p == 0:
            return p
        if p*p > v:
            return v
    return max(certified_factors(v))


def enumerate_values(limit):
    solutions = []
    visited = 0

    def visit(n, u, v):
        nonlocal visited
        visited += 1
        if u <= v:
            if u == v:
                solutions.append(n)
            return
        if n*v > limit or gcd(v, n) != 1 or u % 2:
            return
        # u/v = 2n divided by the processed successor product, in lowest terms.
        # A nonempty unfinished list forces v > 1 because its processed
        # successor product is strictly between n and 2n.
        assert v > 1
        if u % 4 == 2 and u != v+1:
            return
        p = forced_prime(v)
        z = p
        rest = v//p
        while rest % p == 0:
            z *= p
            rest //= p
        # Exactly one remaining factor of two permits just one odd row.
        # Then u/v=(m+1)/m is already reduced.
        if u % 4 == 2:
            if rest == 1:
                solutions.append(n*v)
            return
        while n*z*rest <= limit:
            num, den = u*z, v*(z+1)
            d = gcd(num, den)
            visit(n*z, num//d, den//d)
            z *= p

    binary = 2
    while binary*(binary+1) <= limit:
        visit(binary, 2*binary, binary+1)
        binary *= 2
    return visited, sorted(solutions)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int)
    args = parser.parse_args()
    print(enumerate_values(args.limit))
