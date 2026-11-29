"""Finite arithmetic for one repeated odd base and at most one nonseed above 61."""
from collections import Counter
from functools import cache
import json
from math import isqrt, prod
from pathlib import Path

from outside_seed import prime_verifier
from smooth_support import primes_up_to, split


SMALL = primes_up_to(61)


def certify_lifts(r):
    # At this starting precision r has order two. Squaring doubles the
    # order at every further bit; each toggle is checked directly.
    bits = 96
    mask = (1 << bits)-1
    diff = r*r-1
    start = ((diff & -diff).bit_length()-1)
    powers = {j: pow(r, 1 << (j-start+1), mask+1) for j in range(start,bits)}
    for j, power in powers.items():
        assert power % (1 << (j+1)) == 1+(1 << j)
    divisors = [1]
    for p in SMALL[1:]:
        if p != r:
            divisors += [p*d for d in divisors]
    count, minimum = 0, None
    binary_parts = sorted({2, (r+1) & -(r+1)})
    assert max(binary_parts)*max(divisors)+1 < 2**84
    for d in divisors:
        for binary in binary_parts:
            target = (-binary*d-1) & mask
            initial = target % (1 << start)
            if initial not in (1,r % (1 << start)):
                continue
            exponent = int(initial != 1)
            value = r**exponent
            for j, power in powers.items():
                if (value ^ target) & (1 << j):
                    exponent += 1 << (j-start+1)
                    value = value*power & mask
            assert value == target and exponent >= 1 << 50, (r,d,exponent)
            count += 1
            minimum = exponent if minimum is None else min(minimum, exponent)
    return len(binary_parts)*len(divisors), count, minimum


def large_smooth_rows():
    # For even e, r^e+1 = 2d. For odd e, (r^e+1)/(r+1) = d.
    # In each case d divides the squarefree product of the small odd primes.
    divisors = [1]
    for p in SMALL[1:]:
        divisors += [p*d for d in divisors]
    radical = max(divisors)
    pairs = []
    e = 2
    while 67**(e-1) < 2*radical:
        def target(r):
            value = r**e+1
            return value//(r+1) if e%2 else value
        lower = target(67)
        for d in divisors:
            desired = d if e%2 else 2*d
            if desired < lower:
                continue
            lo, hi = 67, 1 << ((desired.bit_length()+e-2)//(e-1)+1)
            while lo <= hi:
                r = (lo+hi)//2
                value = target(r)
                if value < desired:
                    lo = r+1
                elif value > desired:
                    hi = r-1
                else:
                    if all(r % p for p in range(2,isqrt(r)+1)):
                        factors, remainder = split(r**e+1,SMALL)
                        if remainder == 1 and all(v == 1 for p,v in factors.items() if p>2):
                            pairs.append((r,e))
                    break
        e += 1
    return sorted(pairs)


@cache
def row(value):
    factors, residual = split(value, SMALL)
    return tuple(factors), residual


def completion(a, r, e, seed):
    # All odd bases except r are simple. Each factor above 61 in a successor
    # of an odd base must be the same single exterior prime and appear once.
    initial = set(seed) | {r}
    queue = list(initial)
    reached = initial.copy()
    exterior = None
    while queue:
        p = queue.pop()
        value = r**e+1 if p == r else p+1
        factors, residual = row(value)
        if r > 61:
            while residual % r == 0:
                residual //= r
        if residual > 1:
            if r > 61 and r not in seed:
                return None
            if exterior is not None or residual in initial:
                return None
            exterior = residual
            # Any genuine solution has a prime here. Keeping a composite
            # candidate until the final identity can only add candidates.
            factors = (*factors, exterior)
        for q in factors:
            if q != 2 and q not in reached:
                reached.add(q)
                queue.append(q)
    n = 2**a * r**e * prod(p for p in reached if p != r)
    sigma = (2**a+1)*(r**e+1)*prod(p+1 for p in reached if p != r)
    if sigma == 2*n:
        if exterior is not None and exterior not in SMALL:
            raise ValueError(('surviving exterior claim needs primality proof', exterior))
        return n
    return None


def verify(data):
    assert len(SMALL[1:]) == 17
    assert sum(((p+1) & -(p+1)).bit_length()-1 for p in SMALL[1:]) == 33
    assert 1000000*54**2 < 2**50
    lifts = {r: certify_lifts(r) for r in SMALL[1:]}
    check = prime_verifier(data['primes'])
    solutions = set()
    tested = 0
    large = large_smooth_rows()
    tested_large = 0
    for a in range(1,196):
        factors = data['seeds'][str(a)]
        assert prod(factors) == 2**a+1
        for p in set(factors):
            check(p)
        for r in SMALL[1:]:
            if any(p != r and v > 1 for p,v in Counter(factors).items()):
                continue
            for e in range(2, 3*a+201):
                n = completion(a,r,e,factors)
                tested += 1
                if n is not None:
                    solutions.add(n)
        for r,e in large:
            if any(p != r and v > 1 for p,v in Counter(factors).items()):
                continue
            n = completion(a,r,e,factors)
            tested_large += 1
            if n is not None:
                solutions.add(n)
        for r in set(factors):
            if r <= 61 or any(p != r and v > 1 for p,v in Counter(factors).items()):
                continue
            limit = (2**a+1)**3 * (4*prod(SMALL[1:])+1)
            e = 2
            while r**e <= limit:
                if (r,e) not in large:
                    n = completion(a,r,e,factors)
                    tested_large += 1
                    if n is not None:
                        solutions.add(n)
                e += 1
    return lifts, tested, large, tested_large, sorted(solutions)


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('binary_seeds_195.json').read_text())
    lifts, pairs, large, extra, solutions = verify(data)
    if solutions != [90]:
        raise ValueError(('unexpected classification', solutions))
    print('base, cofactors, lifted residues, least exponent')
    for r, result in lifts.items():
        print(r, *result)
    print('large smooth rows:', large)
    print('small-base cases, large-base cases, solutions:', pairs, extra, solutions)
