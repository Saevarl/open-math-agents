"""Exact path-product bounds for odd binary exponents. Run with Python 3."""
from fractions import Fraction as F
from functools import cache
from math import prod

from forest_gap_search import ROOTS
from mersenne_chain_search import possible_prime


@cache
def path_cap(root, depth):
    """Each prime successor is 2*m*root-1 with m = 1 mod 3."""
    if depth == 0:
        return F(root + 1, root - 1)
    caps = [F(134 * root, 134 * root - 2)]
    for m in range(1, 67, 3):
        successor = 2 * m * root - 1
        if possible_prime(successor):
            caps.append(path_cap(successor, depth - 1))
    return F(root + 1, root) * max(caps)


def general_bounds():
    for k in (11, 23, 29, 37, 41, 43, 47, 53, 59):
        n = 2**k - 1
        assert any(pow(b, n - 1, n) != 1 for b in (3, 5, 7, 11))
    cap7, cap31 = F(64, 51), F(256, 243)
    for r, cap in [(7, cap7), (31, cap31)]:
        s = 2*r - 1
        assert not possible_prime(2*s - 1)
        assert F(r+1,r) * F(8*r,8*r-2) <= cap
        assert F(r+1,r) * F(s+1,s) * F(8*s,8*s-2) == cap
    pure = F(4, 3) * cap7 * cap31 / (1 - F(1, 2**59))
    pure *= prod(F(p+1, p-1) for p in ROOTS if p > 31)
    assert pure < F(224, 125)
    for h, a in [(F(1,16), 7), (F(1,15), 9)]:
        assert pure / ((1+h) * (1-F(7,3)*h)) < 2 / (1+F(1,2**a))
    for q in [7, 11, 13, 17]:
        root_bound = pure
        power_sum = F(4, 3*(q-1))
        if q == 7:
            root_bound /= cap7
        if q == 11:
            power_sum = F(2*q+4, 3*(q*q-1))
        if q == 13:
            root_bound *= F(8,7) * F(56,54) / cap7
        assert root_bound * (1+F(1,q*q)) / (1-power_sum) < F(256,129)


def five_bound():
    # When e = 2 mod 4 the path at 7 is exactly 7, 13.
    product = F(4,3)
    for j in range(17):
        for k in range(1,37):
            root = 2**k * 5**j - 1
            if root <= 3 or root % 3 != 1 or not possible_prime(root):
                continue
            if root == 7:
                product *= F(16,13)
            else:
                product *= path_cap(root, 3 if root < 1000 else 0)
    tail = 2 * (F(5,4*2**36) + F(1,4*5**16))
    upper = product * (1+F(1,5**6)) / (1-tail)
    assert upper < F(199,100) < F(1024,513)
    return upper


if __name__ == "__main__":
    general_bounds()
    upper = five_bound()
    print("Odd-exponent inequalities verified. The base-5 upper bound is below 199/100.")
