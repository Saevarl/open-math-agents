"""Reciprocal gap after deleting two nonterminal residual primes.

The preceding reciprocal gap bounds both bases below 16384. All interval
endpoints and subset pruning tests here use rational arithmetic.
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import prod

from two_nonterminal_primes import SMALL, odd_part, order_level, primes_up_to, seed_base, subsets

PRIMES = primes_up_to(16383)[1:]
LARGE = 2**28
HALF = F(1, 2)


@cache
def factors(n):
    """Factor an odd positive integer below 2^28."""
    assert 0 < n < LARGE and n % 2
    result = {}
    for p in PRIMES:
        if p*p > n:
            break
        while n % p == 0:
            result[p] = result.get(p,0)+1
            n //= p
    if n > 1:
        result[n] = 1
    return result


def small_roots():
    states = defaultdict(list)
    for p in PRIMES:
        x, e = p, 1
        while x < LARGE:
            odd = factors(odd_part(x+1))
            if odd:
                other = [r for r,v in odd.items() if v > 1 or r & (r+1)]
                if not other or (len(other)==1 and other[0] < 16384):
                    states[p].append((e, other[0] if other else None))
            x, e = p*x, e+1
    return states


def core(roots, extra_loss=0, refined=False):
    """True when every possible retained product misses the required interval.

    roots contains (base, exponent); None omits a component of size at least
    2^28. extra_loss bounds seed rows involving bases omitted in grouped tests.
    """
    small, next_exponent, limit = (SMALL+(131071,524287),31,2**28) if refined else (SMALL,17,2**22)
    bases = {p for p,e in roots}
    supplied = defaultdict(int)
    initial = F(1)
    for p,e in roots:
        if e is not None:
            x = p**e
            initial *= F(x,x+1)
            for r,v in factors(odd_part(x+1)).items():
                supplied[r] += v
    terminal = {r for r in supplied if r not in bases}
    if any(supplied[r] != 1 or r & (r+1) for r in terminal):
        return True
    powers = [(p, None if e is None else e-supplied[p]) for p,e in roots]
    if any(cap is not None and cap<0 for p,cap in powers):
        return True
    # A dummy base with exponent zero contributes the single factor 1.
    (p,cp),(q,cq) = powers + [(2,0)]*(2-len(powers))
    mandatory = tuple(r for r in small if r in terminal)
    optional = tuple(r for r in small if r not in bases and r not in terminal)
    for chosen in subsets(optional):
        leaves = mandatory+chosen
        v = initial*prod((F(r,r+1) for r in leaves),start=F(1))
        rows, spill = [], F(0)
        for mask in range(2**len(chosen)):
            u = prod(r for i,r in enumerate(chosen) if mask & (1<<i))
            for binary in (2,4):
                first, i = binary*u, 0
                while first<=limit and (cp is None or i<=cp):
                    y, j = first, 0
                    while y<=limit and (cq is None or j<=cq):
                        r = seed_base(y)
                        if r and r not in bases and r not in terminal and r not in leaves:
                            level = order_level(r)[0]
                            if level:
                                rows.append((level,y,mask,r,i,j))
                        y, j = y*q, j+1
                    if cq is None or j<=cq:
                        spill += F(q,(q-1)*y)
                    first, i = first*p, i+1
                if cp is None or i<=cp:
                    spill += F(p*q,(p-1)*(q-1)*first)
        top = HALF + F(4,2**next_exponent) + F(1,2**25) + spill + extra_loss
        for level in {r[0] for r in rows} | {1}:
            options = sorted(r[1:] for r in rows if r[0]==level)
            suffix = [F(0)]*(len(options)+1)
            for i in reversed(range(len(options))):
                suffix[i] = suffix[i+1]+F(1,options[i][0])

            def clear(i, value, spent, used, ep, eq):
                if value <= HALF or value > top+suffix[i]:
                    return True
                if value <= top:
                    return False
                y,mask,r,ip,iq = options[i]
                if not (mask & spent) and r not in used and (
                        cp is None or ep+ip<=cp) and (cq is None or eq+iq<=cq):
                    if not clear(i+1,value*F(y-1,y),spent|mask,used+(r,),ep+ip,eq+iq):
                        return False
                return clear(i+1,value,spent,used,ep,eq)
            if not clear(0,v,0,(),0,0):
                return False
    return True


def verify_large_binary(states):
    assert core([], F(6,5)*(F(1024,1023)**2-1))
    counts = [0,0,0]
    refined = []

    def check(roots, kind):
        counts[kind] += 1
        if not core(roots):
            assert core(roots,refined=True), roots
            refined.append(roots)

    for p in PRIMES:
        if p >= 1024:
            break
        floor = 16384
        for b in sorted({p+1,17,31,61,127,251,503,1021,2039,4093,8191,16384}):
            if b>p and core([(p,None)],F(6*p,5*(p-1)*(b-1))):
                floor = b
                break
        for q in PRIMES:
            if q>=floor:
                break
            if p<q:
                check([(p,None),(q,None)],0)
    for p,items in states.items():
        for e,forced in items:
            for q in ([forced] if forced else PRIMES):
                if p==q:
                    continue
                check([(p,e),(q,None)],1)
                if q<=p:
                    continue
                for f,reverse in states.get(q,[]):
                    if reverse is None or reverse==p:
                        check([(p,e),(q,f)],2)
    return counts, refined


@cache
def bounded_base(z):
    for q in PRIMES:
        if z%q == 0:
            while z%q == 0:
                z //= q
            return q if z==1 else 0
    return 0


def verify_small_binary(states):
    solutions = set()
    least = F(1)
    mixed = F(1)
    for a in range(1,28):
        B, den = 2**a+1, 2**(a+1)
        seeds = {p:p**e for p,e in factors(B).items()}
        terminals = [2**j-1 for j in (2,3,5,7,13,17,19) if j<=a+1 and B%(2**j-1)!=0]
        @cache
        def options(omit):
            keep = [x for r,x in seeds.items() if r not in omit]
            return [(ls,prod(ls)*prod(keep),prod(q+1 for q in ls)*prod(x+1 for x in keep))
                    for ls in subsets(terminals)]
        for omit in subsets(tuple(seeds)):
            if len(omit)<=2:
                for ls,d,h in options(omit):
                    gap = den*d-B*h
                    if 0<gap and gap*least.denominator<least.numerator*den*h:
                        least = F(gap,den*h)
        for p,items in states.items():
            for e,forced in items:
                x = p**e
                if x<=seeds.get(p,1):
                    continue
                for qs in (0,*seeds):
                    if qs==p or (qs and forced and qs!=forced):
                        continue
                    omit = tuple(r for r in seeds if r in (p,qs))
                    for ls,d,h in options(omit):
                        if p in ls:
                            continue
                        D,H = d*x,h*(x+1)
                        gap = den*D-B*H
                        if 0<gap and gap*mixed.denominator<mixed.numerator*den*H:
                            mixed = F(gap,den*H)
                        if gap<=0 or B*H%gap:
                            continue
                        z = B*H//gap
                        if z<3 or z%2==0:
                            continue
                        q = bounded_base(z)
                        if not q or q in (p,*ls) or (forced and q!=forced):
                            continue
                        if (q if q in seeds else 0)!=qs or z<=seeds.get(q,1) or not (z & (z+1)):
                            continue
                        n = 2**a*D*z
                        assert B*H*(z+1)==2*n
                        solutions.add(n)
        options.cache_clear()
    outside = F(1,2**29)
    assert least>F(2,LARGE)+outside and mixed>F(1,LARGE)+outside
    assert solutions=={90}
    return least, mixed, sorted(solutions)


if __name__ == '__main__':
    outside = F(1,2**29)
    assert F(1,16385)+outside < F(1,16384)
    assert F(1,2**29) + F(2,LARGE) + outside + F(9,4)*outside/(1-outside) < F(1,2**25)
    states = small_roots()
    print('Small-root patterns:',sum(map(len,states.values())),flush=True)
    print('Small binary gap and survivors:',verify_small_binary(states),flush=True)
    print('Pair counts and refined checks:',verify_large_binary(states),flush=True)
