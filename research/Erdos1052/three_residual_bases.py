"""Exact seed-product bounds for two reserved primes and three-component completion."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
import json
from math import prod
from pathlib import Path

from outside_seed import prime_verifier
from smooth_support import primes_up_to
from two_residual_bases import prime_base

SHORT = 256
CUTOFF = 1024
TARGET = F(501, 1000)


@cache
def seed_base(x, odd_a):
    p = prime_base(x, False)
    if p is None:
        return None
    residue, order = 2 % p, 1
    while residue != 1:
        residue = 2*residue % p
        order += 1
    if order % 2 == 0 and (order % 4 == 2) == odd_a:
        return p
    return None


def exponent_cases(p, q):
    yield None, F(SHORT, SHORT+1)
    x, e = p, 1
    while x <= SHORT:
        odd = x+1
        while odd % 2 == 0:
            odd //= 2
        while odd % q == 0:
            odd //= q
        if odd == 1:
            yield e, F(x,x+1)
        x, e = x*p, e+1


def core_bound(p, q, e, f, p_factor, q_factor, odd_a):
    pure = F(3,4) if odd_a and 3 not in (p,q) else F(1)
    tail = F(3,4)*(F(p,p-1)*F(q,q-1)-1)
    bound = pure*p_factor*q_factor
    if bound*(1-tail) > TARGET:
        return True
    for binary in (2,4):
        i, row_at_i = 0, binary
        while row_at_i <= CUTOFF:
            j, row = 0, row_at_i
            while row <= CUTOFF:
                if i+j:
                    tail -= F(1,row)
                    if (e is None or i <= e) and (f is None or j <= f):
                        base = seed_base(row-1, odd_a)
                        if base is not None and base not in (p,q):
                            bound *= F(row-1,row)
                j, row = j+1, row*q
            i, row_at_i = i+1, row_at_i*p
    assert 0 <= tail < 1
    return bound*(1-tail) > TARGET


def check_core_products():
    pairs = examined = 0
    for p,q in combinations(primes_up_to(2048)[1:],2):
        pairs += 1
        crude = F(p,p+1)*F(q,q+1)*(F(1) if p==3 else F(3,4))
        total = F(3,4)*(F(p,p-1)*F(q,q-1)-1)
        if crude*(1-total) > TARGET:
            continue
        for e,p_factor in exponent_cases(p,q):
            for f,q_factor in exponent_cases(q,p):
                if e is not None and f is not None:
                    continue
                for odd_a in (False,True):
                    examined += 1
                    assert core_bound(p,q,e,f,p_factor,q_factor,odd_a), (p,q,e,f,odd_a)
    return pairs, examined


def short_core_minimum(p, q, e, f, odd_a):
    x, y = p**e, q**f
    rows = []
    if odd_a and 3 not in (p,q):
        rows.append((3,0,0,4))
    for i in range(e+1):
        for j in range(f+1):
            if i+j:
                for binary in (2,4):
                    row = binary*p**i*q**j
                    base = seed_base(row-1,odd_a)
                    if base is not None and base not in (p,q):
                        rows.append((base,i,j,row))

    def visit(start, value, left_p, left_q, used):
        best = value
        for index in range(start,len(rows)):
            base, i, j, row = rows[index]
            if i > left_p or j > left_q or base in used:
                continue
            updated = value*F(row-1,row)
            if updated > F(1,2):
                best = min(best,visit(index+1,updated,left_p-i,left_q-j,used|{base}))
        return best

    return visit(0,F(x,x+1)*F(y,y+1),e,f,set())


def check_short_products():
    minima = []
    for p,q in combinations(primes_up_to(SHORT)[1:],2):
        for e,_ in exponent_cases(p,q):
            for f,_ in exponent_cases(q,p):
                if e is not None and f is not None:
                    for odd_a in (False,True):
                        minima.append(short_core_minimum(p,q,e,f,odd_a))
    assert min(minima) == F(65,128)
    return len(minima), min(minima)


def completions(U, V, count, least):
    if count == 0:
        if U == V:
            yield ()
        return
    if U <= V:
        return
    if count == 1:
        x, rem = divmod(V,U-V)
        if rem == 0 and x >= least and x % 2:
            yield (x,)
        return
    limit = (2**count-1)*V//(U-V)
    for x in range(least,limit+1,2):
        for rest in completions(U*x,V*(x+1),count-1,x+2):
            yield (x,)+rest


def classify(max_exponent=87, max_bases=3):
    data = json.loads(Path(__file__).with_name('binary_seeds_195.json').read_text())
    check = prime_verifier(data['primes'])
    solutions = set()
    candidates = 0
    for a in range(1,max_exponent+1):
        factors = Counter(data['seeds'][str(a)])
        for p in factors:
            check(p)
        powers = {p:p**e for p,e in factors.items()}
        assert prod(powers.values()) == 2**a+1
        for size in range(min(max_bases,len(powers))+1):
            for raised in combinations(powers,size):
                fixed = [2**a]+[x for p,x in powers.items() if p not in raised]
                U, V = 2*prod(fixed), prod(x+1 for x in fixed)
                for count in range(size,max_bases+1):
                    for extra in completions(U,V,count,3):
                        candidates += 1
                        bases = [prime_base(x,False) for x in extra]
                        if None in bases or len(set(bases)) != count:
                            continue
                        if set(bases).intersection(powers) != set(raised):
                            continue
                        if any(x <= powers.get(p,1) for p,x in zip(bases,extra)):
                            continue
                        n = prod(fixed)*prod(extra)
                        assert prod(x+1 for x in fixed+list(extra)) == 2*n
                        solutions.add(n)
    assert sorted(solutions) == [6,60,90,87360]
    return candidates, sorted(solutions)


if __name__ == '__main__':
    print('prime pairs and detailed cases:', *check_core_products())
    print('short cases and minimum:', *check_short_products())
    print('integer completions and verified solutions:', *classify())
