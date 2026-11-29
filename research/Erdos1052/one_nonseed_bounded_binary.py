"""Classify at most one prime over 61 outside the binary seed through v2(n)=195."""
from collections import Counter
from functools import cache
import json
from math import isqrt, prod
from pathlib import Path

from outside_seed import prime_verifier
from second_prime import fermat_part, possible_roots, regular_cores, two_part
from smooth_support import exhaust, primes_up_to

SMALL = primes_up_to(61)
DIRECT = set(primes_up_to(2048)) - set(SMALL)
fermat_part = cache(fermat_part)


def strip(value, primes):
    factors = {}
    for p in primes:
        while value % p == 0:
            factors[p] = factors.get(p,0)+1
            value //= p
    return factors, value


def smooth_rows(p, support):
    cap = two_part(p+1)*prod(fermat_part(p,q) for q in support if q not in (2,p))
    rows = []
    e, x = 1, p
    while e == 1 or x+1 <= cap*e:
        if (cap*e)%(x+1) == 0:
            row, left = strip(x+1,support)
            if left == 1:
                rows.append((e,row))
        e += 1
        x *= p
    return rows


def exterior_candidates(a, support, cores, weight):
    lower = max(2049,(1<<weight)-1)

    @cache
    def from_sender(p, upper):
        count = len(support)+1
        exponent_cap = 4+2*count*max(upper,max(support))
        fixed = prod(fermat_part(s,p) for s in support if s != p)
        cap = fixed*(upper+1)**(p-1)*exponent_cap**count
        roots = set()
        x = p
        while x <= cap:
            _, residual = strip(x+1,support)
            if residual >= lower:
                for q in possible_roots(residual,lower,upper):
                    if (q+1)%(1<<weight) == 0:
                        roots.add(q)
            x *= p
        return roots

    candidates = set()
    surviving = 0
    for _, upper, forced in cores:
        if upper < lower:
            continue
        surviving += 1
        if upper <= 100000:
            first = lower+(-1-lower)%(1<<weight)
            candidates.update(range(first,upper+1,1<<weight))
        else:
            if not forced or min(forced)>61:
                raise ValueError(('unresolved large interval',a,upper,forced))
            rounded = (1<<upper.bit_length())-1
            candidates.update(q for q in from_sender(min(forced),rounded) if q <= upper)
    return surviving, candidates


def solve(a, seed):
    support = tuple(sorted(set(seed) | set(SMALL)))
    rows = {p: smooth_rows(p,support) for p in support if p != 2}
    rows[2] = [(a,seed)]
    regular = {p: [(e,p**e,row) for e,row in opts] for p,opts in rows.items()}
    visits, cores = regular_cores(support,2049,regular)
    binary = sum(two_part(p+1).bit_length()-1 for p in support if p!=2)
    weight = max(1,a+1-binary)
    surviving, candidates = exterior_candidates(a,support,cores,weight)
    nodes, found = exhaust(a,seed,lambda p: rows[p])
    solutions = set(found)
    screened = 0
    for q in (candidates | DIRECT) - set(support):
        if (q+1)%(1<<weight) or any(q%p==0 for p in SMALL) or pow(2,q-1,q)!=1:
            continue
        if any(q%d==0 for d in range(2,isqrt(q)+1)):
            continue
        exterior_rows = [(e,row) for e,row in smooth_rows(q,support) if row[2]>=weight]
        if not exterior_rows:
            continue
        screened += 1
        allowed = tuple(sorted(support+(q,)))
        # Bind a fresh cache at each q because its receiving primes change.
        @cache
        def options(p):
            return exterior_rows if p==q else smooth_rows(p,allowed)
        count, found = exhaust(a,seed,options)
        nodes += count
        solutions.update(found)
    return (visits,surviving,screened,nodes),solutions


def verify():
    data = json.loads(Path(__file__).with_name('binary_seeds_195.json').read_text())
    check = prime_verifier(data['primes'])
    sums = [0]*4
    solutions = set()
    for a in range(1,196):
        seed = Counter(data['seeds'][str(a)])
        assert prod(p**e for p,e in seed.items()) == 2**a+1
        for p in seed:
            check(p)
        counts, found = solve(a,seed)
        sums = [u+v for u,v in zip(sums,counts)]
        solutions.update(found)
    assert sorted(solutions) == [6,60,90,87360]
    print('core nodes, surviving cores, exterior supports, final nodes:', *sums)
    print('solutions:', sorted(solutions))


if __name__ == '__main__':
    verify()
