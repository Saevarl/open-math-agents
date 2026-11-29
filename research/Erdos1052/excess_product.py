"""Search all unitary perfect numbers with bounded binary exponent and excess product."""
import json
from collections import Counter
from functools import cache
from math import prod
from pathlib import Path

from mersenne_one_exception import certified_factors
from outside_seed import prime_verifier


@cache
def seed_archive():
    data = json.loads(Path(__file__).with_name('binary_seeds_195.json').read_text())
    return data['seeds'], prime_verifier(data['primes'])


def seed_factors(a):
    seeds, certify = seed_archive()
    if str(a) not in seeds:
        return certified_factors(2**a+1)
    factors = seeds[str(a)]
    assert prod(factors) == 2**a+1
    for p in set(factors):
        certify(p)
    return factors


def search(a, bound):
    """All solutions with binary exponent a and excess product at most bound."""
    if a < 1 or bound < 1:
        return 0, []
    binary = 2**a
    seed = Counter(seed_factors(a))
    powers = {}
    solutions = []
    visited = 0

    def visit(demand, weight, excess):
        nonlocal visited
        visited += 1
        pending = demand.keys() - powers.keys()
        if weight + len(pending) > a+1:
            return
        if not pending:
            if weight == a+1 and demand == powers:
                n = binary*prod(p**e for p, e in powers.items())
                assert (binary+1)*prod(p**e+1 for p, e in powers.items()) == 2*n
                solutions.append((n, excess))
            return
        p = min(pending)
        default = max(1, seed[p])
        e = max(default, demand[p])
        cost = excess*p**(e-default)
        while cost <= bound:
            powers[p] = e
            successor = p**e+1
            binary_part = successor & -successor
            new_weight = weight+binary_part.bit_length()-1
            if new_weight + len(pending)-1 <= a+1:
                added = Counter(certified_factors(successor//binary_part))
                if all(q not in powers or demand[q]+v <= powers[q] for q,v in added.items()):
                    visit(demand+added, new_weight, cost)
            cost *= p
            e += 1
        powers.pop(p, None)

    visit(seed, 0, 1)
    return visited, sorted(solutions)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_binary_exponent', type=int)
    parser.add_argument('max_excess_product', type=int)
    args = parser.parse_args()
    nodes = 0
    for a in range(1, args.max_binary_exponent+1):
        count, hits = search(a, args.max_excess_product)
        nodes += count
        if hits:
            print(a, hits, flush=True)
    print('Total visited states', nodes)
