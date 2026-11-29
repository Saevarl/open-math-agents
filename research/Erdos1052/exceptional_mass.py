"""Check three ranked prime bounds for an arbitrary repeated 3 component."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod

from repeated_support_count import PRIMES, initial_bound, path_cap, possible_prime


@cache
def base_bound(repeated):
    return initial_bound(repeated, 2**18)


@cache
def simple_cost(p):
    # A retained simple prime is 2 mod 3. If it supplies a path beginning
    # at r = m*p-1, then m is even and 1 mod 3. Thus m = 4 mod 6.
    tail = F(112*p,112*p-2)
    choices = [path_cap(m*p-1,3) for m in range(4,112,6) if possible_prime(m*p-1)]
    return (1+F(1,p))*max([tail,*choices])


def upper_bound(primes, simple, exponent, delta):
    repeated = tuple(p for p,flag in zip(primes,simple) if not flag)
    cap,z = base_bound(repeated)
    costs = [simple_cost(p) for p,flag in zip(primes,simple) if flag]
    if exponent == 2:
        # The component 3^2 forces 5. If simple, 5 is already spent there.
        if 5 not in primes:
            assert delta < F(1,5)
            return F(0)
        if 5 not in repeated:
            cap *= F(6,5)/simple_cost(5)
    if exponent == 3 and 7 not in repeated:
        # The component 3^3 uses 7, ending the Mersenne path at 7.
        assert delta < F(1,7)
        cap *= F(8,7)/path_cap(7,3)
    denominator = 1-(1+F(4,3)*z)*delta
    assert denominator > 0
    return F(129,128)*(1+F(1,3**exponent))*cap*prod(costs)/denominator


def check():
    assert F(1,10)-F(1,16)>F(1,96)
    assert F(1,96)-F(1,120)>F(1,512)
    rows = []
    for count,stop,delta in [(0,5,F(1,10)),(1,16,F(1,96)),(2,120,F(1,512))]:
        worst = F(0)
        tested = 0
        for primes in combinations((p for p in PRIMES if 5<=p<stop),count):
            for flags in product(*[(False,True) if p%3==2 else (False,) for p in primes]):
                for exponent in (2,3,4):
                    # At exponent four the unmodified upper bound covers all e >= 4.
                    value = upper_bound(primes,flags,exponent,delta)
                    assert value < 2, (primes,flags,exponent)
                    worst = max(value,worst)
                    tested += 1
        rows.append((count,tested,worst))
    return rows


def other_repeated_primes():
    # At most two further bad simple primes if the 3-adic budget has
    # only two units, or three if each spends exactly one unit.
    # The primes 2 mod 3 between 23 and 41 consist of 29 alone.
    # Above that interval the coarse one-path cost decreases with the prime.
    threshold = F(4*41,4*41-2)*(1+F(1,41))
    large = max(threshold,simple_cost(29),simple_cost(23))
    three = max(simple_cost(5)*simple_cost(11)*large,
                simple_cost(5)*simple_cost(17))
    assert simple_cost(5) >= simple_cost(11) >= simple_cost(17) >= large >= 1
    pure = base_bound(())[0]
    term7 = F(8,7)/path_cap(7,3)
    for exponent,known,delta in (
            (2,pure*F(6,5)*simple_cost(11),F(1,256)),
            (3,pure*term7*three,F(1,80)),
            (4,pure*term7*F(42,41)*three,F(1,80))):
        missing = 1/((1-delta**2)*(1-F(4,3)*delta/(1-delta)))
        assert F(129,128)*(1+F(1,3**exponent))*known*missing < 2


def universal_bound():
    # In the only remaining case (3 simple) at most one simple prime is
    # 2 mod 3. Concavity makes the two endpoints suffice.
    d = F(1,14)
    pure = F(129,128)*F(4,3)*base_bound(())[0]
    assert pure < 2*(1+d)*(1-F(7,3)*d)
    assert pure*(1+d) < 2*(1-d/2)
    assert -6+F(7,3)*d < 0


if __name__ == '__main__':
    other_repeated_primes()
    universal_bound()
    for count,tested,worst in check():
        print(f'{count} deletions, {tested} cases, worst below {(100000*worst).__ceil__()}/100000.')
