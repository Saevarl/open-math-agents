"""Enumerate raised forests of small external supply and their binary complements."""
from collections import Counter
from functools import cache
from math import gcd, prod

from excess_product import search
from exterior_gap import choices, rows
from external_supply import external_supply
from mersenne_one_exception import certified_factors
from raised_forest import component_kind
from single_raised_cases import twos


@cache
def divisors(n):
    values = [1]
    for p, e in Counter(certified_factors(n)).items():
        values = [d*p**j for d in values for j in range(e+1)]
    return sorted(values)


def odd_cores(d):
    """Every possible m satisfies d*sigma*(m) = 2^I*m, with each prime in d raised."""
    total = d.bit_length()
    numerator = 1 << total
    seed = Counter(certified_factors(d))
    cores = set()
    nodes = 0

    def visit(last, n, eprod, weight, full, demand):
        nonlocal nodes
        nodes += 1
        slots = total-weight
        gap = numerator*n-d*eprod
        pending = demand.keys()-full.keys()
        if gap <= 0 or len(pending) > slots:
            return

        def insert(x, *, final=False):
            if x <= last or x % 2 == 0 or gcd(x, n) != 1:
                return
            w = twos(x+1)
            if w > slots or (w == slots) != final:
                return
            factors = certified_factors(x)
            p = factors[0]
            if any(q != p for q in factors) or len(factors) < max(demand[p], 2 if p in seed else 1):
                return
            powers = dict(full)
            powers[p] = len(factors)
            supplied = demand+Counter(certified_factors((x+1) >> w))
            if any(supplied[q] > e for q, e in powers.items()):
                return
            if final:
                if supplied == powers and numerator*n*x == d*eprod*(x+1):
                    cores.add(tuple(sorted(powers.items())))
            else:
                visit(x, n*x, eprod*(x+1), weight+w, powers, supplied)

        last_value, rem = divmod(d*eprod, gap)
        if not rem:
            insert(last_value, final=True)
        if slots <= 1:
            return
        # All remaining factors have reciprocal loss at most 1/(x+1).
        upper = slots*numerator*n//gap-1
        if len(pending) == slots:
            for p in pending:
                x = p**max(demand[p], 2 if p in seed else 1)
                while x <= upper:
                    insert(x)
                    x *= p
        elif slots == 2:
            # For the remaining x,y: (g*x-b)(g*y-b)=b*(g+b).
            b = d*eprod
            for left in divisors(b*numerator*n):
                if left*left >= b*numerator*n:
                    break
                x, rem = divmod(left+b, gap)
                if not rem:
                    insert(x)
        else:
            lower = max(last+1, d*eprod//gap+1)
            for x in range(lower | 1, upper+1, 2):
                insert(x)

    visit(1, 1, 1, 0, {}, seed)
    return nodes, sorted(cores)


def high_complements(d, core):
    """Every completion at binary exponent at least 16, with a conservative prime filter."""
    i = d.bit_length()
    half = 1 << (i-1)
    m = prod(p**e for p, e in core)
    nodes = 0
    hits = []

    def visit(last, n, eprod, weight, free, reserve):
        nonlocal nodes
        nodes += 1
        gap = d*n-half*eprod
        if gap <= 0:
            return
        quotient, rem = divmod(half*eprod, gap)
        a = weight+i-1
        if a >= 16 and not rem and quotient == 1 << a:
            hits.append((a, n))
        binary = 1 << max(16, a+1, quotient.bit_length())
        left = binary*d*n
        loss = 2*(len(free)+len(certified_factors(reserve)))+4
        bound = left*loss//(left-(binary+1)*half*eprod)
        for c in divisors(reserve):
            for k, remaining in choices(free, bound):
                for x in rows(last, bound, k*c):
                    if gcd(x, n*m) != 1 or d*n*x <= half*eprod*(x+1):
                        continue
                    simple = component_kind(x)
                    if simple is None:
                        continue
                    available = remaining | {x} if simple else remaining
                    visit(x, n*x, eprod*(x+1), weight+twos(x+1), available, reserve//c)

    visit(1, 1, 1, 0, frozenset(), d)
    return nodes, hits


def classify(limit):
    total_nodes = total_cores = high_nodes = 0
    max_excess = 1
    for d in range(3, limit+1, 2):
        nodes, cores = odd_cores(d)
        total_nodes += nodes
        total_cores += len(cores)
        for core in cores:
            max_excess = max(max_excess, prod(p**(e-1) for p, e in core))
            count, hits = high_complements(d, core)
            assert not hits, (d, core, hits)
            high_nodes += count
    low_nodes = 0
    solutions = []
    for a in range(1, 16):
        nodes, hits = search(a, max_excess)
        low_nodes += nodes
        for n, c in hits:
            if c > 1:
                valuations, _ = external_supply(a, set(certified_factors(c)))
                d = prod(p**e for p, e in valuations.items())
                if d <= limit:
                    solutions.append((n, a, c, d))
    return total_nodes, total_cores, high_nodes, max_excess, low_nodes, solutions


if __name__ == '__main__':
    result = classify(63)
    print(result)
    assert result == (75715, 13, 52386, 4725, 1408, [(90, 1, 3, 3)])
