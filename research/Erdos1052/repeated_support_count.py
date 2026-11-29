"""Bound the number of repeated odd bases in a unitary perfect number missing 3.

Each branch checks every possible value of the next repeated prime, including
the unbounded tail. Arithmetic intervals are rounded outwards on a dyadic grid.
"""
from bisect import bisect_left
from fractions import Fraction as F
from math import isqrt, prod

from odd_binary_sources import path_cap, possible_prime


def primes_below(n):
    sieve = bytearray(b"\x01") * n
    for p in range(2, isqrt(n-1)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes(len(sieve[p*p::p]))
    return tuple(p for p in range(2,n) if sieve[p])


PRIMES = primes_below(2000)
SCALE = 2**80


def ceiling(x):
    return -(-x.numerator // x.denominator)


def initial_bound(bases, cutoff):
    """Admit every source in the box and sum the exact parity-eligible tail."""
    z = prod((F(q,q-1) for q in bases),start=F(1))
    signed = prod((F(q,q-(1 if q%3 == 1 else -1)) for q in bases),start=F(1))
    terms = [2**k for k in range(1,cutoff.bit_length())]
    for q in bases:
        extra = []
        for t in terms:
            y = q*t
            while y <= cutoff:
                extra.append(y)
                y *= q
        terms.extend(extra)
    # 2 sum 1/y over all eligible y is z + signed/3. For each retained
    # y, subtract a downward bound, preserving an upper bound for the tail.
    tail = ceiling(SCALE*(z+signed/3))
    top = SCALE
    for y in terms:
        if y % 3 != 2:
            continue
        tail -= (2*SCALE)//y
        r = y-1
        if r <= 3 or r in bases or not possible_prime(r):
            continue
        cap = path_cap(r, 3 if r<1000 else 0)
        top = ceiling(top*cap)
    if tail >= SCALE:
        raise ArithmeticError("increase the cutoff")
    repeat = prod((1+F(1,q*q) for q in bases),start=F(1))
    return F(top, SCALE-tail)*repeat, z


def check(h, cutoff, smallest=5, singleton_three=False):
    """Prove the count for any selection of at most h repeated bases."""
    threshold = F(256,129)*F(3,4) if singleton_three else F(512,257)
    visited = 0
    def visit(bases,index):
        nonlocal visited
        visited += 1
        cap, z = initial_bound(bases,cutoff)
        if cap >= threshold:
            raise ValueError(("unresolved known bases", bases))
        remaining = h-len(bases)
        if remaining == 0:
            return
        for i in range(index,len(PRIMES)-remaining+1):
            smallest_possible = PRIMES[i:i+remaining]
            # Future bases are distinct and in increasing order.
            new_z = prod(F(q,q-1) for q in smallest_possible)
            extra = F(4,3) * z * (new_z-1)
            repeats = prod(1+F(1,q*q) for q in smallest_possible)
            if extra < 1 and cap*repeats < threshold*(1-extra):
                return
            visit(bases+(PRIMES[i],),i+1)
        raise ArithmeticError("the finite prime table ended before the tail bound")
    visit((),bisect_left(PRIMES,smallest))
    return visited


def check_residual():
    # Costs of sources involving at least one of the as-yet unselected bases.
    first = PRIMES[bisect_left(PRIMES,5):][:11]
    max_z = prod(F(q,q-1) for q in first)
    delta = F(1,1024)
    extra = F(4,3)*max_z*delta/(1-delta)
    assert extra < 1
    assert F(512,257) / ((1-extra)*(1-delta**2)) < 2/(1+F(1,2**11))


if __name__ == "__main__":
    print("3 absent, at most eleven repeated bases",check(11,262144))
    print("odd binary exponent, both 3 and 5 unrepeated, at most two repeated bases",
          check(2,65536,smallest=7,singleton_three=True))
    check_residual()
