"""Certify all solutions whose prime divisors outside 2^a+1 are at most P."""
import argparse
import json
from collections import Counter
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
from second_prime import fermat_part, two_part
from smooth_support import exhaust, primes_up_to, split


def elliptic_leaf(root, certificate):
    """Verify elliptic orders over every prime divisor and return the terminal prime claim."""
    current = root
    for n, trace, cofactor, a, (x, y) in certificate:
        if n != current or n < 3 or n % 2 == 0 or cofactor <= 0:
            raise ValueError(('invalid elliptic step', n))
        q, rem = divmod(n+1-trace, cofactor)
        # This rounded sufficient bound is a little stronger than the Hasse threshold.
        upper = isqrt(isqrt(n))+1
        if rem or q >= n or q <= (upper+1)**2:
            raise ValueError(('invalid elliptic order bound', n, q))
        x, y = x % n, y % n
        b = (y*y-x**3-a*x) % n
        if gcd(4*a**3+27*b*b,n) != 1:
            raise ValueError(('singular curve', n))

        def add(left, right):
            if left is None:
                return right
            if right is None:
                return left
            x1,y1 = left
            x2,y2 = right
            if x1 == x2:
                if (y1+y2) % n == 0:
                    return None
                if y1 != y2:
                    raise ValueError(('incompatible elliptic ordinates', n))
                slope = (3*x1*x1+a)*pow(2*y1, -1, n) % n
            else:
                slope = (y2-y1)*pow(x2-x1, -1, n) % n
            x3 = (slope*slope-x1-x2) % n
            return x3, (slope*(x1-x3)-y1) % n

        def multiply(k, point):
            result = None
            while k:
                if k % 2:
                    result = add(result, point)
                k //= 2
                if k:
                    point = add(point, point)
            return result

        point = multiply(cofactor, (x,y))
        if point is None or multiply(q, point) is not None:
            raise ValueError(('invalid elliptic point order', n))
        current = q
    if current >= root:
        raise ValueError(('empty elliptic certificate', root))
    return current


def prime_verifier(proofs):
    @cache
    def check(q):
        if q == 2:
            return
        proof = proofs[str(q)]
        if isinstance(proof, dict):
            check(elliptic_leaf(q, proof['ecpp']))
            return
        witness, factors = proof
        if not (q>2 and all(2<=r<q for r in factors) and prod(factors)==q-1):
            raise ValueError(('invalid predecessor factorization', q))
        for r in set(factors):
            check(r)
        if pow(witness,q-1,q)!=1 or any(gcd(pow(witness,(q-1)//r,q)-1,q)!=1 for r in set(factors)):
            raise ValueError(('invalid Lucas primality witness', q))
    return check


def binary_limit(primes, bound):
    c = sum(two_part(p+1).bit_length()-1 for p in primes[1:])
    j = (bound+1).bit_length()-1
    return (c-1)*j//(j-2)


def witness_excludes(a, q, bound, small_radical):
    """No q^e+1 can be supported on the small primes and the binary seed."""
    seed = 2**a+1
    residue = q % seed
    for j in range(a+1):
        common = gcd(seed, residue+1)
        if not (j>0 and 2**(j+1)>=bound and common==1):
            exponent = 2**j
            if q.bit_length()*exponent > 250000:
                return False
            value = q**exponent+1
            support = small_radical*common
            while True:
                shared = gcd(value, support)
                if shared == 1:
                    break
                value //= shared
            if value == 1:
                return False
        residue = residue*residue % seed
    return True


def count_excludes(a, primes, bound):
    """Upper-bound the binary units from the distinct large seed primes."""
    units = sum(two_part(p+1).bit_length()-1 for p in primes[1:])
    if a+1 <= units:
        return False
    _, remaining = split(2**a+1, primes)
    for d in range(1,a+1):
        if a % d or (a//d)%2 == 0:
            continue
        group = 1
        while True:
            hit = gcd(remaining,2**d+1)
            if hit == 1:
                break
            group *= hit
            remaining //= hit
        if group == 1:
            continue
        # Every prime here has order 2*d. Trial divisors in increasing
        # order strip all earlier primes before a composite could divide.
        step = 2*d
        candidate = 1+step*((bound-1)//step+1)
        while candidate <= 100000000 and candidate*candidate <= group:
            if group % candidate == 0:
                units += two_part(candidate+1).bit_length()-1
                while group % candidate == 0:
                    group //= candidate
            candidate += step
        if group > 1 and candidate*candidate > group:
            units += two_part(group+1).bit_length()-1
        elif group > 1:
            # At most this many distinct remaining progression members fit.
            smallest_product = candidate
            while smallest_product <= group:
                units += 1 if a%2==0 else 2
                candidate += step
                smallest_product *= candidate
    return remaining == 1 and units < a+1


def solve(bound, table):
    primes = primes_up_to(bound)
    limit = binary_limit(primes, bound)
    check = prime_verifier(table['primes'])
    solutions = set()
    small_radical = prod(primes)
    nodes = 0
    @cache
    def small_part(p):
        return two_part(p+1)*prod(fermat_part(p,q) for q in primes if q!=2 and q!=p)

    for a in range(1,limit+1):
        if a in table.get('count',[]):
            if not count_excludes(a,primes,bound):
                raise ValueError(('binary count failed', a))
            continue
        if str(a) in table.get('witness',{}):
            q = table['witness'][str(a)]
            check(q)
            if q <= bound or (2**a+1)%q or not witness_excludes(a,q,bound,small_radical):
                raise ValueError(('failed successor witness', a, q))
            continue
        factors = table['seeds'][str(a)]
        if prod(factors)!=2**a+1:
            raise ValueError(('invalid binary factorization', a))
        for q in set(factors):
            check(q)
        seed = Counter(factors)
        large = sorted(q for q in seed if q>bound)
        @cache
        def choices(p):
            cap = small_part(p)*prod(fermat_part(p,q) for q in large if q!=p)
            x, e = p, 1
            rows = []
            while e<=1 or x+1<=cap*e:
                if (cap*e)%(x+1)==0:
                    row, left = split(x+1,primes)
                    for q in large:
                        while left%q==0:
                            row[q]=row.get(q,0)+1
                            left//=q
                    if left==1:
                        rows.append((e,row))
                x*=p
                e+=1
            return rows
        if all(any(e>=seed[q] for e,_ in choices(q)) for q in large):
            count, found = exhaust(a,seed,choices)
            nodes += count
            solutions.update(found)
    return limit,nodes,sorted(solutions)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int)
    parser.add_argument('table',type=Path)
    args=parser.parse_args()
    if args.bound<16:
        parser.error('requires bound >= 16')
    print('binary limit, search nodes, solutions',solve(args.bound,json.loads(args.table.read_text())))
