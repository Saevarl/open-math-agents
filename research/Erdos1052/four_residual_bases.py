"""Check the inverse products after deleting three primes from the odd quotient."""
from functools import lru_cache
from itertools import product

from smooth_support import primes_up_to
from three_residual_bases import classify, seed_base

SCALE = 2**84
SHORT = 256
CUTOFF = 2048
GAP = SCALE // 2**12


def ceil_ratio(numerator, denominator):
    return -(-numerator//denominator)


def exponent_options(p, primes, short=SHORT):
    # Zero represents the case p^e > SHORT.
    yield 0
    power, exponent = p, 1
    while power <= short:
        odd = power+1
        while odd % 2 == 0:
            odd //= 2
        for q in primes:
            while odd % q == 0:
                odd //= q
        if odd == 1:
            yield exponent
        power *= p
        exponent += 1


def reciprocal_mass(primes, exponents):
    num = den = 1
    for p,e in zip(primes,exponents):
        if e:
            num *= p**(e+1)-1
            den *= (p-1)*p**e
        else:
            num *= p
            den *= p-1
    return ceil_ratio(3*(num-den)*SCALE,4*den)


@lru_cache(maxsize=512)
def seed_rows(primes):
    rows = []
    def extend(index, row, powers):
        if index == len(primes):
            if any(powers):
                rows.append((row,powers,seed_base(row-1,True),seed_base(row-1,False)))
            return
        exponent = 0
        while row <= CUTOFF:
            extend(index+1,row,powers+(exponent,))
            row *= primes[index]
            exponent += 1
    for binary in (2,4):
        extend(0,binary,())
    return sorted(rows)


def subset_check(rows, exponents, room, low, high, tail, target):
    # suffix[i] permits every remaining row simultaneously.
    suffix = [0]*(len(rows)+1)
    suffix[-1] = low*(SCALE-tail)//SCALE
    for i in reversed(range(len(rows))):
        w = rows[i][0]
        suffix[i] = suffix[i+1]*(w-1)//w

    def visit(i, lower, upper, remaining, used):
        if lower*suffix[i]//SCALE > target or upper <= SCALE//2:
            return True
        if i == len(rows):
            return False
        w, powers, base = rows[i]
        if base not in used and all(not e or j <= t for e,t,j in zip(exponents,remaining,powers)):
            rest = [t-j for t,j in zip(remaining,powers)]
            if not visit(i+1,lower*(w-1)//w,ceil_ratio(upper*(w-1),w),rest,used|{base}):
                return False
        return visit(i+1,lower,upper,remaining,used)

    return visit(0,SCALE,high,room,set())


def separates(primes, gap, short=SHORT):
    target = SCALE//2+gap
    for exponents in product(*(exponent_options(p,primes,short) for p in primes)):
        low = high = SCALE
        room = list(exponents)
        for p,e in zip(primes,exponents):
            if not e:
                low = low*short//(short+1)
                continue
            x = p**e
            low = low*x//(x+1)
            high = ceil_ratio(high*x,x+1)
            w = x+1
            for j,q in enumerate(primes):
                while w % q == 0:
                    if exponents[j]:
                        room[j] -= 1
                    w //= q
        if any(t < 0 for t in room):
            continue
        mass = reciprocal_mass(primes,exponents)
        pure_allowed = 3 not in primes
        crude = low*3//4 if pure_allowed else low
        if crude*(SCALE-mass)//SCALE > target:
            continue
        for odd in (True,False):
            allowed = []
            tail = mass
            for w, powers, odd_base, even_base in seed_rows(primes):
                if any(e and j > e for e,j in zip(exponents,powers)):
                    continue
                tail -= SCALE//w
                if any(e and j > t for e,t,j in zip(exponents,room,powers)):
                    continue
                base = odd_base if odd else even_base
                if base is not None and base not in primes:
                    allowed.append((w,powers,base))
            if odd and pure_allowed:
                allowed.insert(0,(4,(0,)*len(primes),3))
            assert 0 <= tail < SCALE
            if not subset_check(allowed,exponents,room,low,high,tail,target):
                return False
    return True


def check_triples():
    candidates = primes_up_to(8192)[1:]
    calls = [0]*4
    def extend(prefix,start):
        calls[len(prefix)] += 1
        missing = 3-len(prefix)
        if missing == 0:
            assert separates(prefix,GAP), prefix
            return
        for i in range(start,len(candidates)):
            p = candidates[i]
            if p > SHORT+1 and separates(prefix,GAP+ceil_ratio(4*missing*SCALE,p)):
                break
            extend(prefix+(p,),i+1)
    extend((),0)
    return calls


if __name__ == '__main__':
    print('prefixes by length:',check_triples())
    print('integer completions and verified solutions:',classify(139,4))
