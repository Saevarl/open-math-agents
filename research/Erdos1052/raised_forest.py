"""Exact finite searches for a reciprocal gap and the exclusion of excess five."""

from functools import cache
from math import gcd


@cache
def component_kind(x):
    """False means composite, True allows a prime, and None rules out a prime power."""
    for base in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if x != base and pow(base, x - 1, x) != 1:
            break
    else:
        # A composite passing these tests only adds choices to the search.
        return True

    # Every proper power of an odd prime is an integer power of an odd base >= 3.
    for exponent in range(2, x.bit_length()):
        if 3**exponent > x:
            break
        lo, hi = 1, 1 << ((x.bit_length() + exponent - 1) // exponent)
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if mid**exponent <= x:
                lo = mid
            else:
                hi = mid
        if lo**exponent == x:
            return False
    return None


def check(excess_five):
    """Follow every possible next component up to its state-specific bound."""
    L = 2**39
    binary = 2**196 if excess_five else 2**38
    mandatory = (7, 13, 25) if excess_five else ()
    nodes = max_bound = max_depth = 0

    def visit(last, free, fives, cursor, num, den, depth):
        nonlocal nodes, max_bound, max_depth
        nodes += 1
        max_depth = max(max_depth, depth)
        if excess_five:
            # num/den is the inverse abundancy of the selected odd components.
            left = 2*binary*num
            right = (binary+1)*den
            cost = left * (2*(len(free)+fives)+4)
        else:
            left = 2*binary*num*(L-3)
            right = (binary+1)*den*(L-1)
            cost = 2*binary*num*(L-1)*(2*len(free)+4)
        assert left > right
        bound = cost // (left-right)
        max_bound = max(max_bound, bound)
        if not excess_five:
            assert bound < 2*L-1
        if cursor < len(mandatory):
            bound = min(bound, mandatory[cursor])
        choices = [(1, free)]
        for q in sorted(free):
            choices += [(d*q, remain-{q}) for d, remain in choices if 2*d*q <= bound+1]
        for d, remain in choices:
            for used in range(fives+1):
                y = 2*d*5**used
                while y <= bound+1:
                    x = y-1
                    y *= 2
                    if x <= last or 2*num*x <= den*(x+1) or gcd(num, x) != 1:
                        continue
                    if excess_five and x % 5 == 0 and x != 25:
                        continue
                    simple = component_kind(x)
                    if simple is None:
                        continue
                    available = remain | {x} if simple else remain
                    advance = cursor < len(mandatory) and x == mandatory[cursor]
                    visit(x, available, fives-used, cursor+advance, num*x, den*(x+1), depth+1)

    visit(1, frozenset(), 2 if excess_five else 0, 0, 1, 1, 0)
    return nodes, max_bound, max_depth


if __name__ == '__main__':
    print('Reciprocal gap', check(False), flush=True)
    print('Excess five', check(True), flush=True)
