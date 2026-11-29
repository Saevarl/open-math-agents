"""Exact reciprocal certificate and prime-power search for five residual bases."""
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, product
import json
from math import prod
from pathlib import Path

from four_residual_bases import SCALE, SHORT as FIRST_SHORT_LIMIT, ceil_ratio, separates, subset_check
from outside_seed import prime_verifier
from smooth_support import primes_up_to
from two_residual_bases import prime_base

SHORT_LIMIT = 4096
ROW_LIMIT = 32768
GAP = SCALE//2**17


@cache
def order_level(p):
    """Return v₂(ord_p(2)) and whether that order is a power of two."""
    odd = p-1
    while odd % 2 == 0:
        odd //= 2
    residue = pow(2,odd,p)
    level = 0
    while residue != 1:
        residue = residue*residue % p
        level += 1
    return level, pow(2,2**level,p) == 1


@lru_cache(maxsize=256)
def level_rows(primes, limit=ROW_LIMIT):
    rows = []
    def extend(index, value, exponents):
        if index == len(primes):
            if any(exponents):
                base = prime_base(value-1,False)
                level = order_level(base)[0] if base and base not in primes else 0
                rows.append((value,exponents,base,level))
            return
        exponent = 0
        while value <= limit:
            extend(index+1,value,exponents+(exponent,))
            exponent += 1
            value *= primes[index]
    for binary in (2,4):
        extend(0,binary,())
    return sorted(rows)


def exponent_options(p, primes, short=SHORT_LIMIT):
    x, e = p, 1
    while x <= short:
        odd = x+1
        while odd % 2 == 0:
            odd //= 2
        for q in primes:
            while odd % q == 0:
                odd //= q
        if odd == 1:
            yield e
        x *= p
        e += 1
    yield 0


def refined_bound(primes, gap=GAP, short=SHORT_LIMIT, row_limit=ROW_LIMIT):
    rows = level_rows(primes,row_limit)
    levels = {s for _,_,_,s in rows if s}
    # None also covers all unlisted levels without assuming any forced seed.
    for exponents in product(*(exponent_options(p,primes,short) for p in primes)):
        low = high = SCALE
        capacity = list(exponents)
        for p,e in zip(primes,exponents):
            if not e:
                x = p
                while x <= short:
                    x *= p
                low = low*x//(x+1)
                continue
            x = p**e
            low = low*x//(x+1)
            high = ceil_ratio(high*x,x+1)
            value = x+1
            for j,q in enumerate(primes):
                while value % q == 0:
                    if exponents[j]:
                        capacity[j] -= 1
                    value //= q

        for level in [*sorted(levels|{1}), None]:
            room = capacity.copy()
            for i,(p,e) in enumerate(zip(primes,exponents)):
                if e and order_level(p) == (level,True):
                    room[i] = -1 if e == 1 else room[i]-1
            if min(room) < 0:
                continue
            num = den = 1
            for p,e,k in zip(primes,exponents,room):
                if e:
                    num *= p**(k+1)-1
                    den *= (p-1)*p**k
                else:
                    num *= p
                    den *= p-1
            tail = ceil_ratio(3*SCALE*(num-den),4*den)
            allowed = []
            for row,powers,base,s in rows:
                if any(e and j > k for e,j,k in zip(exponents,powers,room)):
                    continue
                tail -= SCALE//row
                if s == level:
                    allowed.append((row,powers,base))
            if level == 1 and 3 not in primes:
                allowed.insert(0,(4,(0,)*len(primes),3))
            assert 0 <= tail < SCALE
            if not subset_check(allowed,exponents,room,low,high,tail,SCALE//2+gap):
                return False
    return True


def check_quadruples():
    primes = primes_up_to(33000)[1:]
    visits = [0]*5
    refined = 0
    def visit(prefix,start):
        nonlocal refined
        visits[len(prefix)] += 1
        missing = 4-len(prefix)
        if missing == 0:
            if not separates(prefix,GAP):
                refined += 1
                assert refined_bound(prefix), prefix
            return
        for i in range(start,len(primes)):
            p = primes[i]
            if p > FIRST_SHORT_LIMIT+1 and separates(prefix,GAP+ceil_ratio(4*missing*SCALE,p)):
                break
            visit(prefix+(p,),i+1)
    visit((),0)
    return visits, refined


TRIAL = primes_up_to(2048)[1:]


@cache
def supplied_powers(x):
    """Odd factors certified within the trial division budget."""
    odd = (x+1)//((x+1) & -(x+1))
    factors = {}
    for p in TRIAL:
        if p*p > odd:
            if odd > 1:
                factors[odd] = 1
            break
        while odd % p == 0:
            factors[p] = factors.get(p,0)+1
            odd //= p
    return factors


def raise_requirements(needed,component):
    for p,e in supplied_powers(component).items():
        needed[p] = needed.get(p,1)*p**e


def binary_weight(x):
    return ((x+1) & -(x+1)).bit_length()-1


def classify(max_exponent=171, max_bases=5, weight_start=17, weight_bound=76):
    data = json.loads(Path(__file__).with_name('binary_seeds_195.json').read_text())
    certify = prime_verifier(data['primes'])
    visits = 0
    found = set()
    def visit(a,U,V,k,least,known,needed,weight):
        nonlocal visits
        visits += 1
        if weight+k > a+1 or any(x < needed.get(p,1) for p,x in known.items()):
            return
        required = needed.keys()-known.keys()
        if len(required) > k:
            return
        if k == 0:
            if U == V and weight == a+1:
                n = 2**a*prod(known.values())
                assert (2**a+1)*prod(x+1 for x in known.values()) == 2*n
                found.add(n)
            return
        if U <= V:
            return
        if k == 1:
            x,rem = divmod(V,U-V)
            candidates = [(x,None)] if rem == 0 and x >= least and x%2 else []
        else:
            limit = (2**k-1)*V//(U-V)
            if len(required) == k:
                candidates = []
                for p in sorted(required):
                    x = needed[p]
                    while x < least:
                        x *= p
                    while x <= limit:
                        candidates.append((x,p))
                        x *= p
            else:
                candidates = ((x,None) for x in range(least,limit+1,2))
        for x,p in candidates:
            if p is None:
                p = prime_base(x,False)
            if p is None or p in known or x < needed.get(p,1):
                continue
            updated = needed.copy()
            raise_requirements(updated,x)
            visit(a,U*x,V*(x+1),k-1,x+2,{**known,p:x},updated,weight+binary_weight(x))

    for a in range(1,max_exponent+1):
        seed = Counter(data['seeds'][str(a)])
        for p in seed:
            certify(p)
        powers = {p:p**e for p,e in seed.items()}
        assert prod(powers.values()) == 2**a+1
        if a >= weight_start and a+1 > 2*len(seed)+weight_bound:
            continue
        for size in range(min(max_bases,len(seed))+1):
            for raised in combinations(seed,size):
                known = {p:x for p,x in powers.items() if p not in raised}
                needed = powers.copy()
                for x in known.values():
                    raise_requirements(needed,x)
                U = 2**(a+1)*prod(known.values())
                V = (2**a+1)*prod(x+1 for x in known.values())
                weight = sum(map(binary_weight,known.values()))
                for k in range(size,max_bases+1):
                    visit(a,U,V,k,3,known,needed,weight)
    return visits, sorted(found)


if __name__ == '__main__':
    print('prefixes and refined quadruples:',*check_quadruples())
    visits, solutions = classify()
    assert solutions == [6,60,90,87360]
    print('completion nodes and solutions:', visits, solutions)
