"""Exact completion with at most two odd prime-power components to determine."""
from collections import Counter
from functools import cache
from itertools import combinations
import json
from math import isqrt, prod
from pathlib import Path

from outside_seed import prime_verifier
from smooth_support import primes_up_to

SMALL = primes_up_to(1023)[1:]


@cache
def prime_base(x, capped):
    if x < 3 or x % 2 == 0:
        return None
    divisors = SMALL if capped else range(3, isqrt(x)+1, 2)
    for p in divisors:
        if x % p == 0:
            residual = x
            while residual % p == 0:
                residual //= p
            return p if residual == 1 else None
    return None if capped else x


def first_powers(limit, capped):
    if not capped:
        return (x for x in range(3, limit+1, 2) if prime_base(x, False))
    def powers():
        for p in SMALL:
            x = p
            while x <= limit:
                yield x
                x *= p
    return powers()


def completions(U, V, count, capped):
    if count == 0:
        if U == V:
            yield ()
        return
    if U <= V:
        return
    if count == 1:
        if V % (U-V) == 0:
            yield (V//(U-V),)
        return
    for x in first_powers(3*V//(U-V), capped):
        divisor = (U-V)*x - V
        if divisor > 0:
            y, remainder = divmod(V*(x+1), divisor)
            if remainder == 0 and y > x:
                yield x, y


def verify():
    data = json.loads(Path(__file__).with_name('binary_seeds_195.json').read_text())
    check_prime = prime_verifier(data['primes'])
    found = set()
    for a in range(1,60):
        binary = 2**a
        seed = Counter(data['seeds'][str(a)])
        for p in seed:
            check_prime(p)
        powers = {p: p**e for p,e in seed.items()}
        assert prod(powers.values()) == binary+1
        capped = a >= 7
        for size in range(min(2,len(seed))+1):
            for raised in combinations(seed,size):
                fixed = [binary]+[x for p,x in powers.items() if p not in raised]
                U = 2*prod(fixed)
                V = prod(x+1 for x in fixed)
                for count in range(size,3):
                    for extra in completions(U,V,count,capped):
                        bases = [prime_base(x,capped) for x in extra]
                        if None in bases or len(set(bases)) != count:
                            continue
                        if set(bases).intersection(seed) != set(raised):
                            continue
                        if any(x <= powers.get(p,1) for p,x in zip(bases,extra)):
                            continue
                        n = prod(fixed)*prod(extra)
                        assert prod(x+1 for x in fixed+list(extra)) == 2*n
                        found.add(n)
    assert sorted(found) == [6,60,90,87360]
    return sorted(found)


if __name__ == '__main__':
    print(verify())
