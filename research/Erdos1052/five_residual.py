"""Bound the reciprocal mass outside 5 when v2(n) is odd and v5(n)=2 mod 4."""
from fractions import Fraction as F
from math import gcd, prod

from repeated_support_count import initial_bound, path_cap, possible_prime

ANCHORS = (3, 7, 13, 19, 79)


def extra_cost(delta):
    """Unselected repeated factors and sources involving an unselected base."""
    return 1 / ((1 - delta**2) * (1 - F(5, 3)*delta/(1-delta)))


def small_cases():
    # For a=7 there are at most eight odd components, including 5.
    assert F(129,128)*F(26,25)*prod(1+F(1,p) for p in (3,7,13,19,31,37,43)) < 2
    cutoff = 2**18
    terminal = F(16,13) / path_cap(7,3)
    # 5^e+1 uses the simple 13. The complete path at 7 is (7,13).
    old_cap = initial_bound((5,),cutoff)[0] / F(26,25)
    assert F(513,512)*F(4,3)*old_cap*terminal*(1+F(1,5**6))*extra_cost(F(1,512)) < 2
    # If 19 or 79 is missing, two distinct paths using 5 exactly once
    # have at most one source below 1279 since 319 is composite.
    assert 319 == 11*29
    late = F(1280,1278)
    early = max(path_cap(19,3),path_cap(79,3),late)
    # A single source using 5 twice is at least 49.
    mixed = max(early*late, F(50,48))
    pure = initial_bound((),cutoff)[0]*terminal
    assert F(513,512)*F(4,3)*F(26,25)*pure*mixed*extra_cost(F(1,1024)) < 2


def window_options(lower, unspent):
    # In [lower,2*lower-1) every eligible successor has the form
    # 2^i times a subset product of the old unspent primes, minus one.
    products = [1]
    for prime in unspent:
        products.extend([u*prime for u in products if u*prime <= lower])
    options = []
    for u in products:
        exponent = (2*lower//u).bit_length()-1
        p = (u << exponent)-1
        if lower <= p < 2*lower-1 and p not in ANCHORS and p%3 == 1 and possible_prime(p):
            options.append(p)
    return options


def square_case(a, bits=38):
    """Use a=None for every odd a at least 65; otherwise use the specified a."""
    delta = F(1,2**bits)
    cost = extra_cost(delta)
    binary = 2**(65 if a is None else a)
    # num/den equals half the selected odd abundancy, including 5^2.
    num = 13*prod(p+1 for p in ANCHORS)
    den = 25*prod(ANCHORS)
    unspent = (19,79)
    stack = [(3,unspent,num,den,window_options(3,unspent),13)]
    visited = 0
    while stack:
        lower,unspent,num,den,options,v = stack.pop()
        visited += 1
        if a is not None and v > a+1:
            continue
        if a is None:
            if num >= den:
                continue
        else:
            assert num*(binary+1) != den*binary, 'exact equality requires examination'
            if num*(binary+1) > den*binary or v == a+1:
                continue
        # Future paths start at an unspent prime's successor, a Mersenne
        # prime, or a source involving an extra repeated base.
        count = len(unspent)
        if lower > 3 and ((binary+1)*num*(lower+1)**(count+1)*cost.numerator
                         < binary*den*(lower-1)**count*(lower-3)*cost.denominator):
            continue
        # No extra repeated prime can divide y+1 in the next window.
        assert lower < 2**bits, 'window reached an unenumerated source'
        if not options:
            new = 2*lower-1
            stack.append((new,unspent,num,den,window_options(new,unspent),v))
            continue
        p = options[0]
        stack.append((lower,unspent,num,den,options[1:],v))
        spent = prod(q for q in unspent if (p+1)%q == 0)
        rest = tuple(q for q in unspent if (p+1)%q)
        surviving = [q for q in options[1:] if gcd(q+1,spent) == 1]
        twos = ((p+1) & -(p+1)).bit_length()-1
        stack.append((lower,(p,)+rest,num*(p+1),den*p,surviving,v+twos))
    return visited


if __name__ == '__main__':
    small_cases()
    high = square_case(None)
    finite = sum(square_case(a) for a in range(9,65,2))
    print(f'All branches closed. {high} nodes for a >= 65 and {finite} for the 28 smaller exponents.')
