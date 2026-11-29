"""Exhaust unitary perfect numbers supported on primes up to a specified bound."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from math import isqrt, prod


def primes_up_to(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((bound-p*p)//p + 1)
    return [p for p, present in enumerate(sieve) if present]


def split(value, primes):
    factors = {}
    for p in primes:
        if p*p > value:
            if 1 < value <= primes[-1]:
                factors[value] = 1
                value = 1
            break
        while value % p == 0:
            factors[p] = factors.get(p, 0) + 1
            value //= p
    return factors, value


def components(primes):
    """For each reached prime, find all positive e with a smooth successor."""
    order_divisors = {q: split(q-1, primes)[0] for q in primes[1:]}

    @cache
    def rows(p):
        # Each odd q hits only e = d mod 2d for d = ord_q(p)/2.
        weights = Counter()
        for q, divisors in order_divisors.items():
            if q == p:
                continue
            order = q-1
            for t in divisors:
                while order % t == 0 and pow(p, order//t, q) == 1:
                    order //= t
            if order % 2:
                continue
            power = q
            while pow(p, q-1, power*q) == 1:
                power *= q
            weights[order//2] += power.bit_length()
        binary = ((p+1) & -(p+1)).bit_length()
        total = binary + sum(weights.values())
        base = p.bit_length()-1
        limit = 2
        while limit*base <= total + limit.bit_length():
            limit *= 2
        # e*base - bit_length(e) is nondecreasing, including beyond limit.
        budgets = [binary] * limit
        for d, weight in weights.items():
            for e in range(d, limit, 2*d):
                budgets[e] += weight
        options = []
        for e in range(1, limit):
            if e*base <= budgets[e] + e.bit_length():
                factors, rest = split(p**e+1, primes)
                if rest == 1:
                    options.append((e, factors))
        return options

    return rows


def viable_rows(a, seed, options):
    """Discard unreachable components and those exceeding an incoming valuation bound."""
    allowed = {2: [(a, seed)]}
    todo = list(seed)
    while todo:
        q = todo.pop()
        if q not in allowed:
            allowed[q] = [(e, row) for e, row in options(q) if row.get(2,0) <= a+1]
            for _, row in allowed[q]:
                todo.extend(t for t in row if t not in allowed)
    while True:
        incoming = Counter()
        for choices in allowed.values():
            maxima = Counter()
            for _, row in choices:
                maxima |= Counter(row)
            incoming.update(maxima)
        ceilings = {p: max((e for e, _ in choices), default=0) + (p==2)
                    for p, choices in allowed.items()}
        new = {p: [(e, row) for e, row in choices if e+(p==2) <= incoming[p] and
                   all(v <= ceilings[q] for q, v in row.items())]
               for p, choices in allowed.items()}
        reachable = {2}
        todo = [2]
        while todo:
            for _, row in new[todo.pop()]:
                for q in row:
                    if q not in reachable:
                        reachable.add(q)
                        todo.append(q)
        new = {p: new[p] for p in reachable}
        if new == allowed:
            return new
        allowed = new


def exhaust(a, seed, options):
    choices = viable_rows(a, seed, options)
    nodes = 0
    solutions = []
    if not choices[2]:
        return nodes, solutions

    def visit(selected, received):
        nonlocal nodes
        nodes += 1
        pending = [q for q in received if q not in selected]
        if received.get(2, 0) + len(pending) > a+1:
            return
        if not pending:
            if all(received.get(p, 0) == e+(p==2) for p, e in selected.items()):
                n = prod(p**e for p, e in selected.items())
                assert prod(p**e+1 for p, e in selected.items()) == 2*n
                solutions.append(n)
            return
        # Choose the most constrained mandatory prime. Every row is considered.
        smallest = None
        for q in pending:
            remaining = [(e, row) for e, row in choices[q] if e >= received[q] and
                         all(received.get(t, 0)+v <= selected[t]+(t==2)
                             for t, v in row.items() if t in selected)]
            if not remaining:
                return
            if smallest is None or len(remaining) < len(smallest[1]):
                smallest = (q, remaining)
        q, remaining = smallest
        for e, row in remaining:
            selected[q] = e
            visit(selected, received + Counter(row))
            del selected[q]

    visit({2: a}, Counter(seed))
    return nodes, solutions


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int)
    args = parser.parse_args()
    if args.bound < 2:
        parser.error('bound must be at least two')
    options = components(primes_up_to(args.bound))
    solutions = []
    total = 0
    for a, seed in options(2):
        nodes, found = exhaust(a, seed, options)
        print('binary exponent', a, 'nodes', nodes, 'solutions', found, flush=True)
        total += nodes
        solutions.extend(found)
    print('bound', args.bound, 'nodes', total, 'solutions', sorted(solutions))


if __name__ == '__main__':
    main()
