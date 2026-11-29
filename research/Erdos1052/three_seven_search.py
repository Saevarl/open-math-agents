"""Replay the finite search for the odd and high two-adic classes of the binary exponent.

Usage: python3 three_seven_search.py odd
       python3 three_seven_search.py high

Each run uses exact integer arithmetic. This is a research computation.
The dyadic search and Graham chain bound follow the reductions by
@adammcarter and @aroth01. See three_seven_search.md for the hypotheses.
"""
import argparse
from functools import cache
from math import gcd, prod

SMALL_PRIMES_PRODUCT = 307444891294245705  # Odd primes through 47.
MERSENNE_EXPONENTS = (2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127)
ANCHORS = (23, 137, 547)
TARGET_SCALE = 2**256
SEED_MODULUS = 2**21


@cache
def composite(q):
    return (q > 47 and gcd(q, SMALL_PRIMES_PRODUCT) != 1) or (
        q > 3 and pow(3, q - 1, q) != 1
    )


def window_options(n, open_primes, successor_product, budget):
    """List candidate primes in [n, 2n-1) by the odd part of their successor."""
    options = []
    for j in reversed(range(budget + 1)):
        odd_part = 3**j
        if odd_part > n or odd_part * successor_product % 3 ** (budget + 1) == 0:
            continue

        def subsets(i, u):
            if i == len(open_primes):
                power = 1 << ((2 * n // u).bit_length() - 1)
                if n < power * u < 2 * n:
                    options.append(power * u - 1)
                return
            c = open_primes[i]
            if c * u <= n:
                subsets(i + 1, c * u)
            subsets(i + 1, u)

        subsets(0, odd_part)
    return options


def search(high):
    budget = 7 if high else 6
    modulus = 3 ** (budget + 1)
    nodes = 0

    def visit(n, fixed, opens, successors, primes, options, seen_seed):
        nonlocal nodes
        nodes += 1
        if 4374 * primes <= 2188 * successors:
            return

        available = 0
        while available < budget and 3 ** (available + 1) * successors % modulus:
            available += 1
        length = len(opens) + available
        live = [q for q in options if q != 3 and q not in fixed and not composite(q)]
        floor = min(live, default=2 * n - 1)
        mersenne = next((2**e - 1 for e in MERSENNE_EXPONENTS if 2**e - 1 >= floor), floor)
        gain_num, gain_den = 1, 1
        if high and not seen_seed:
            if available == 0:
                return
            length -= 1
            gain_den = max(floor, SEED_MODULUS + 1)
            gain_num = gain_den + 1
        if floor >= 5 and (
            (TARGET_SCALE + 1) * 2188 * successors * (floor + 1) ** length
            * (mersenne + 1) * gain_num
            < TARGET_SCALE * 4374 * primes * (floor - 1) ** length
            * (mersenne - 3) * gain_den
        ):
            return
        if n.bit_length() > 350:
            raise RuntimeError("unclosed path exceeded the diagnostic window")

        for i, y in enumerate(options):
            if y == 3 or y in fixed or composite(y):
                continue
            new_successors = successors * (y + 1)
            spent = gcd(y + 1, primes)
            tail = options[i + 1:]
            new_opens = tuple(c for c in opens if (y + 1) % c)
            if y != 547:
                new_opens = (y,) + new_opens
            remaining = [q for q in tail if q != y and gcd(q + 1, spent) == 1
                         and (q + 1) * new_successors % modulus]
            candidate_seed = y % SEED_MODULUS == 1 and y % 3 == 2
            visit(n, fixed, new_opens, new_successors, primes * y, remaining,
                  seen_seed or candidate_seed)
            visit(n, fixed, opens, successors, primes, tail, seen_seed)
            return
        n = 2 * n - 1
        visit(n, tuple(p for p in fixed if p >= n), opens, successors, primes,
              window_options(n, opens, successors, budget), seen_seed)

    successors = prod(p + 1 for p in ANCHORS)
    visit(3, ANCHORS, (), successors, prod(ANCHORS),
          window_options(3, (), successors, budget), False)
    return nodes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("odd", "high"))
    args = parser.parse_args()
    print(args.family, "exhausted", search(args.family == "high"), flush=True)
