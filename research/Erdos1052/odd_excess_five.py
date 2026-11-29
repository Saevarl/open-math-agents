"""Finite forest certificate for odd binary exponent and excess product five."""
from collections import Counter
from math import prod

from five_residual_bases import order_level
from smooth_support import primes_up_to


def rows_up_to(limit):
    primes = primes_up_to(limit+1)[1:]
    bits = {p: 1 << i for i,p in enumerate(primes)}
    rows = []
    for p in primes:
        x = p
        while x <= limit:
            # Only seeds can have higher powers apart from the prescribed 25.
            allowed = x == 25 if p == 5 else x == p or order_level(p)[0] == 1
            if allowed:
                odd = x+1
                odd //= odd & -odd
                factors = Counter()
                rest = odd
                for q in primes:
                    if rest == 1:
                        break
                    while rest % q == 0:
                        factors[q] += 1
                        rest //= q
                assert rest == 1 and prod(q**e for q,e in factors.items()) == odd
                if 3 not in factors and factors[5] <= 2 and all(
                        e == 1 for q,e in factors.items() if q != 5):
                    edges = sum(bits[q] for q in factors if q != 5)
                    rows.append((x, p, bits[p], factors[5], edges))
            x *= p
    return sorted(rows), bits


def check(limit=6400):
    rows, bits = rows_up_to(limit)
    mandatory = {7,13,25}
    assert mandatory <= {x for x, *_ in rows}
    required = bits[3] | bits[19] | bits[79]
    completed = survivors = 0
    binary = 2**196
    first_exponent = (limit+1).bit_length()

    def visit(index, bases, simple, available, used_fives, num, den):
        nonlocal completed, survivors
        while index < len(rows):
            x, p, base, fives, children = rows[index]
            index += 1
            possible = (not bases & base and used_fives+fives <= 2
                        and children & available == children and 2*num*x > den*(x+1))
            if not possible:
                if x in mandatory:
                    return
                continue
            if x not in mandatory:
                visit(index, bases, simple, available, used_fives, num, den)
            bases |= base
            available &= ~children
            if x == p:
                simple |= base
                if p != 3:
                    available |= base
            used_fives += fives
            num *= x
            den *= x+1
        completed += 1
        paths = available.bit_count()+2-used_fives
        # Each continuation or new leaf consuming 5 loses at most 2/(limit+1).
        # Mersenne leaves beyond the cutoff lose at most 4/2^first_exponent.
        scale = (limit+1)*2**first_exponent
        loss = 2*paths*2**first_exponent + 4*(limit+1)
        if 2*binary*num*(scale-loss) > (binary+1)*den*scale:
            return
        survivors += 1
        assert simple & required == required

    visit(0, 0, 0, 0, 0, 1, 1)
    return len(rows), completed, survivors


if __name__ == '__main__':
    print(check())
