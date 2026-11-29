"""Bound binary valuation in the odd-exponent family with sole repeated component 3^7."""
from argparse import ArgumentParser
from collections import Counter
import json
from math import gcd
from pathlib import Path

from three_smooth_sources import graph
from outside_seed import prime_verifier
from smooth_support import primes_up_to, split


def path_weights(cutoff):
    # The three forced rows form a whole path. Each is already spent, including
    # 547, which divides 3^7+1. No other simple row can touch any of them.
    fixed = {23, 137, 547}
    available = {}
    for p, parents in graph(cutoff).items():
        if p not in fixed and all(t in available for t in parents):
            available[p] = parents
    future = {}
    roots = []
    for p, parents in reversed(available.items()):
        part = p+1
        w = (part & -part).bit_length()-1
        total = w + future.get(p, 0)
        for t in parents:
            future[t] = max(future.get(t, 0), total)
        if not parents:
            part >>= w
            j = 0
            while part % 3 == 0:
                part //= 3
                j += 1
            assert part == 1
            roots.append((j, total))
    mersenne = [value for j, value in roots if j == 0]
    budget = [0]*5
    for j, value in roots:
        if 1 <= j <= 4:
            for b in range(4, j-1, -1):
                budget[b] = max(budget[b], value + budget[b-j])
    # 3^7, 23, 137, 547 return 2+3+1+2. The binary row, 23 and
    # 137 use at least three of the seven available factors of 3.
    small = 8 + sum(mersenne) + budget[4]
    # At most one nonseed above the cutoff permits at most one more Mersenne
    # root. Each remaining path has at most one simple seed, of weight <=2.
    paths = len(mersenne) + 1 + 4
    # An additional unit at a seed charges a distinct prime 2 mod 3.
    # The forced rows have already used 23 and 137, leaving at most four.
    seed = paths + min(paths, 4)
    return small, seed, len(mersenne), budget[4]


def verify_rows(a, rows, primes, check_large_prime, small_and_seed):
    """Assume at most one large nonseed. Every recorded source must be forced."""
    binary = 2**a+1
    seen = set()
    odd_supply = 1
    threes = 0
    exterior = 1
    for p in rows:
        if p in seen or (p not in (2,3) and odd_supply % p):
            raise ValueError(('row is not forced', a, p))
        if p not in (2,3):
            check_large_prime(p)
        seen.add(p)
        value = binary if p == 2 else 2188 if p == 3 else p+1
        odd = value // (value & -value)
        while odd % 3 == 0:
            odd //= 3
            threes += 1
        if threes > 7 or gcd(odd, odd_supply) > 1:
            return 'repeated factor'
        odd_supply *= odd
        small, residual = split(value, primes)
        if any(q > 3 and e > 1 for q,e in small.items()):
            return 'square factor'
        if p != 2 and residual > 1:
            # Any factor above the cutoff in this row also dividing the binary
            # seed would occur twice in 2n. Otherwise the unique such prime
            # must equal the entire residual product, including multiplicity.
            exterior *= residual
            if any(pow(g,exterior-1,exterior) != 1 for g in (2,3,5,7) if g < exterior):
                return 'composite residual'
            weight = ((exterior+1) & -(exterior+1)).bit_length()-1
            if small_and_seed+weight < a+1:
                return 'insufficient return'
    raise ValueError(('rows do not establish the claim', a))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('cutoff', type=int)
    parser.add_argument('certificate', nargs='?', type=Path)
    args = parser.parse_args()
    if args.cutoff < 547:
        parser.error('cutoff must include the three forced simple primes')
    small, seed, m, charged = path_weights(args.cutoff)
    limit = 2*(small+seed)-1
    print(f'cutoff={args.cutoff} small={small} large_seed={seed} '
          f'Mersenne_roots={m} other_root_weight={charged} '
          f'two_nonseeds_for_odd_a_above={limit}')
    if args.certificate:
        data = json.loads(args.certificate.read_text())
        if data['cutoff'] != args.cutoff:
            raise ValueError('cutoff mismatch')
        primes = primes_up_to(args.cutoff)
        small_primes = set(primes)
        check = prime_verifier(data['primes'])
        def check_prime(p):
            if p not in small_primes:
                check(p)
        counts = Counter(verify_rows(a, data['rows'][str(a)], primes, check_prime, small+seed)
                         for a in range(263, limit+1, 2))
        print('verified finite exponents', sum(counts.values()), dict(counts))
