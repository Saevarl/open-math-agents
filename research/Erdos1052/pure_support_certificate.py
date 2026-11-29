"""Verify the finite bounds in pure_support.md. Run with Python 3."""

from array import array
from fractions import Fraction
from math import isqrt

M = 2**23
Q = 2**20
SCALE = 2**48


def primes_through(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = bytes((limit - p * p) // p + 1)
    return prime


def initial_mass(prime):
    allowed = bytearray(prime)
    for p in range(3, M + 2, 4):
        if prime[p]:
            allowed[p - 1 : M + 1 : p] = bytes((M - (p - 1)) // p + 1)
    scale = 10**12
    numerator = 0
    for p in range(5, M + 1, 4):
        if prime[p]:
            denom = p if p % 8 == 1 and allowed[p] else p * p
            numerator += (scale + denom - 1) // denom
    return Fraction(numerator, scale)


def semigroup_mass(prime):
    limit = M // 2
    allowed = bytearray(b"\x01") * (limit + 1)
    for p in range(3, limit + 1, 4):
        if prime[p]:
            allowed[p::p] = bytes(limit // p)
    scale = 10**12
    numerator = sum((scale + 2*b - 1) // (2*b) for b in range(1, limit + 1, 2) if allowed[b])
    return Fraction(numerator, scale)


def sieve_denominators():
    smallest = array("I", range(Q + 1))
    for p in range(3, isqrt(Q) + 1, 2):
        if smallest[p] == p:
            for d in range(p * p, Q + 1, 2 * p):
                if smallest[d] == d:
                    smallest[d] = p

    weights = array("Q", [0]) * (Q + 1)
    weights[1] = SCALE
    running = 0
    lower = {}
    for d in range(1, Q + 1):
        if d > 1 and d % 2:
            p = smallest[d]
            m = d // p
            if m % p:
                forbidden = 1 if p % 4 == 1 else 2
                weights[d] = weights[m] * forbidden // (p - forbidden)
        running += weights[d]
        if d & (d - 1) == 0:
            lower[d.bit_length() - 1] = Fraction(100 * running // SCALE, 100)
    return lower


def log_upper(n):
    def on_unit_interval(x):
        # For 1 <= x <= 2, z lies in [0, 1/3]. Bound the rest geometrically.
        z = (x - 1) / (x + 1)
        partial = sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(8))
        return 2 * partial + 2 * z**17 / (17 * (1 - z * z))

    exponent = n.bit_length() - 1
    return exponent * on_unit_interval(Fraction(2)) + on_unit_interval(Fraction(n, 2**exponent))


def log_lower(x):
    z = (x - 1) / (x + 1)
    return 2 * (z + z**3 / 3)


def check_analytic_constants():
    square_roots = (1, 3, 7, 9, 11, 19, 21, 23)
    terms = [(Fraction(2, 15) ** j / (r * r), j * log_upper(3) + 2 * log_upper(r))
             for j in range(4) for r in square_roots]
    slope = sum(w for w, _ in terms) / 2
    intercept = Fraction(45, 100) - sum(w * shift for w, shift in terms) / 2
    assert slope > Fraction(6684, 10000) and intercept > Fraction(729, 10000)

    mass = Fraction(1)
    mean_log_upper = Fraction(0)
    for p, cutoff in ((3, 14), (7, 5), (11, 4), (19, 3), (23, 3), (31, 2)):
        factors = [(Fraction(1), 0)]
        factors.extend((Fraction(2 ** (i - 2), p**i), i) for i in range(2, cutoff + 1))
        total_weight = sum(w for w, _ in factors)
        mass *= total_weight
        mean_log_upper += sum(w * i for w, i in factors) * log_upper(p) / total_weight
    assert mass > Fraction(13916, 10000)
    assert 2 * mass**2 > 27 * Fraction(3, 8)**2
    assert mean_log_upper < Fraction(13, 10)
    assert Fraction(69, 100) < log_lower(Fraction(2)) and log_upper(2) < Fraction(694, 1000)
    assert log_upper(3) < Fraction(11, 10)
    assert log_lower(Fraction(512, 257)) > Fraction(17, 25)
    assert Fraction(18, 17)**8 < Fraction(8, 5)


def main():
    check_analytic_constants()
    prime = primes_through(M + 1)
    initial = initial_mass(prime)
    lower = sieve_denominators()
    coefficient = Fraction(1, 8) + Fraction(1, 256) + Fraction(1, M)
    middle = coefficient * Fraction(694, 1000) * sum(1 / lower[k // 2 - 4] for k in range(23, 48))
    assert 20 * Fraction(69, 100) - Fraction(13, 10) >= Fraction(25, 2)
    assert Fraction(353, 100)**2 < Fraction(25, 2)
    tail = 4 * coefficient / Fraction(3, 8) / Fraction(353, 100)
    extra = Fraction(1, 8 * isqrt(M)) + Fraction(1, M)
    total = initial + middle + tail + extra
    assert initial <= Fraction(144133775322, 10**12)
    assert middle < Fraction(144, 1000) and tail < Fraction(390, 1000)
    assert total < Fraction(17, 25)
    assert total < Fraction(677673, 10**6)
    assert semigroup_mass(prime) < Fraction(132, 100)
    omission = 1 / (1 - Fraction(6, 300))
    enlarged_coefficient = coefficient + Fraction(1, 8)
    sifted_mass = omission * (Fraction(132, 100) + enlarged_coefficient / coefficient * Fraction(534, 1000))
    sifted_mass += Fraction(1, 8 * isqrt(M))
    assert sifted_mass < Fraction(2421, 1000)
    combined = Fraction(677673, 10**6) + (1 + Fraction(600, 599) * sifted_mass) / 300
    z = Fraction(255, 769)
    assert combined < 2 * (z + z**3 / 3 + z**5 / 5)
    print("Mixed-support log upper bound at reciprocal sum 1/300:", float(combined))
    print("Lower bounds for G at powers of two:", [lower[j] for j in range(7, 21)])
    print("Certified rational upper bound:", total)
    print("Decimal approximation:", float(total))


if __name__ == "__main__":
    main()
