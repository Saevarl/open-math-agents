"""Rational interval certificate for the numerical inequalities in exponent_product.md."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations

SCALE = 2**40
TERMS = 15
# 2 * sum_{j>=TERMS} z^(2*j+1)/(2*j+1), for 0 <= z <= 1/3.
TAIL = Q(2, (2*TERMS+1)*3**(2*TERMS+1)) / (1-Q(1,9))


def series(x):
    z = (x-1)/(x+1)
    return 2*sum(z**(2*j+1)/(2*j+1) for j in range(TERMS))


@cache
def ln_bounds(x):
    x = Q(x)
    assert x>0
    if x<1:
        lower,upper = ln_bounds(1/x)
        return -upper,-lower
    k = x.numerator.bit_length()-x.denominator.bit_length()
    if x < 2**k:
        k -= 1
    y = x/2**k
    assert 1<=y<2
    lower = k*LOG_TWO_PARTIAL + series(y)
    upper = lower+(k+1)*TAIL
    return Q((SCALE*lower).__floor__(),SCALE), Q((SCALE*upper).__ceil__(),SCALE)


LOG_TWO_PARTIAL = series(Q(2))


def lo(x): return ln_bounds(x)[0]
def hi(x): return ln_bounds(x)[1]


def coarse(bases):
    k = len(bases)
    c_upper = sum(hi(p+1) for p in bases)
    return (sum(lo(p)+lo(lo(p)) for p in bases) - k*hi(c_upper)
            + k*lo(2) - 2)


def sharp(bases):
    a_lower = sum(lo(p) for p in bases)
    c_lower = sum(lo(p+1) for p in bases)
    c_upper = sum(hi(p+1) for p in bases)
    rhs_upper = len(bases)*hi(c_upper) - lo(lo(2))
    rhs_upper += sum(hi((p-1)/(2*lo(p))) for p in bases if p!=2)
    return 2*a_lower*(1-1/c_lower)-rhs_upper


def verify():
    assert lo(12)>2 and lo(256)>5 and lo(Q(39,10))>Q(13,10)
    assert (Q(4)-Q(2,129))*Q(99,100) > Q(39,10)
    assert 1+Q(129,128)/4 < Q(13,10)
    small = [sharp((2,*s)) for j in range(1,5) for s in combinations((3,5,7,11),j)]
    # The middle part has k-2 entries, namely 3,...,2k-3.
    for k in range(2,6):
        bases = (2,*range(3,2*k-2,2),13)
        assert len(bases)==k
        small.append(coarse(bases))
    many = [coarse((2,*range(3,2*k,2))) for k in range(6,129)]
    assert min(small)>0 and min(many)>0
    return min(small),min(many)


if __name__=='__main__':
    print('Certified lower margins',verify())
