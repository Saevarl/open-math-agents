"""Check cyclotomic size inequalities and the binary contractions of the known solutions."""
from collections import Counter
from math import gcd, prod

from excess_product import seed_factors
from external_supply import external_supply
from mersenne_one_exception import certified_factors


def odd_divisors(n):
    return [d for d in range(1, n+1, 2) if n % d == 0]


def cyclotomic_layers(a):
    h = a & -a
    layers = {}
    for d in odd_divisors(a//h):
        previous = prod(v for j, v in layers.items() if d % j == 0)
        layer, rem = divmod(2**(h*d)+1, previous)
        assert rem == 0
        layers[d] = layer
    return layers


def verify_layers(a):
    h = a & -a
    u = a//h
    binary_seed = prod(seed_factors(a))
    assert binary_seed == 2**a+1
    layers = cyclotomic_layers(a)
    assert prod(layers.values()) == binary_seed
    positive = spoiled = squarefree_spoiled = 0
    for d, layer in layers.items():
        primes = set(certified_factors(d))
        radical = prod(primes)
        y = 2**(h*(d//radical))
        phi = (d//radical)*prod(p-1 for p in primes)
        power = 2**(h*phi)
        if len(primes) % 2 == 0:
            positive += 1
            assert power < layer and layer*y <= power*(y+1)
            if gcd(layer, binary_seed//layer) > 1:
                spoiled += 1
                squarefree_spoiled += radical == d
        else:
            assert layer < power and power*y < layer*(y+1)
    shared = gcd(u, binary_seed)
    assert spoiled <= sum(e for p,e in Counter(certified_factors(u)).items() if shared % p == 0)
    assert squarefree_spoiled <= len(set(certified_factors(shared)))
    expected = (len(layers)+prod(1-e for e in Counter(certified_factors(u)).values()))//2
    assert positive == expected
    return len(layers), positive, spoiled


def excess_and_supply(n):
    full = Counter(certified_factors(n))
    a = full.pop(2)
    seed = Counter(seed_factors(a))
    raised = {p for p, e in full.items() if e > max(1, seed[p])}
    excess = prod(p**(full[p]-max(1, seed[p])) for p in raised)
    if not raised:
        return full, a, raised, excess, 1
    valuation, _ = external_supply(a, raised)
    return full, a, raised, excess, prod(p**e for p, e in valuation.items())


def clean_block(full, raised, q):
    """Product of the trees of an isolated unitary seed block, or None if it pays supply."""
    pending = list(set(certified_factors(q)))
    seen = set()
    while pending:
        p = pending.pop()
        if p in raised:
            return None
        assert p not in seen and p in full
        seen.add(p)
        pending.extend(t for t in certified_factors(p**full[p]+1) if t != 2)
    z = prod(p**full[p] for p in seen)
    sigma = prod(p**full[p]+1 for p in seen)
    weight = (sigma & -sigma).bit_length()-1
    assert q*sigma == (1 << weight)*z and z < sigma < 2*z
    return z, weight


def verify_solution(n):
    full, a, raised, c, d = excess_and_supply(n)
    assert (2**a+1)*prod(p**e+1 for p, e in full.items()) == 2*n
    bseed = 2**a+1
    h = a & -a
    counted = []
    for index, layer in cyclotomic_layers(a).items():
        if gcd(layer, bseed//layer) == 1 and len(set(certified_factors(index))) % 2 == 0:
            counted.append(clean_block(full, raised, layer) is not None)
    assert sum(counted) <= (2 if h == 1 else 1)
    assert counted.count(False) <= len(certified_factors(d))
    contractions = []
    for t in odd_divisors(a//h):
        b = h*t
        if b == a:
            continue
        smaller = 2**b+1
        q = bseed//smaller
        if gcd(q, smaller) != 1:
            continue
        block = clean_block(full, raised, q)
        if block is None:
            continue
        z, weight = block
        assert weight == a-b and n % ((2**a)*z) == 0
        lowered = (n//((2**a)*z))*(2**b)
        factors = Counter(certified_factors(lowered))
        assert prod(p**e+1 for p,e in factors.items()) == 2*lowered
        assert excess_and_supply(lowered)[1:] == (b, raised, c, d)
        contractions.append((n, lowered, a, b))
    return contractions


if __name__ == '__main__':
    checks = [verify_layers(a) for a in range(1, 196)]
    print('Layers, positive layers, nonunitary positive layers', tuple(map(sum, zip(*checks))))
    hits = [hit for n in (6, 60, 90, 87360, 146361946186458562560000)
            for hit in verify_solution(n)]
    assert hits == [(87360, 60, 6, 2)]
    print('Clean contractions of the five known numbers', hits)
    for p, mass_cap, least_val, threshold, kmax in [(17, 11, 255, 236, 8),
                                                     (257, 177, 1023, 836, 10)]:
        lower_power = 1 << (p.bit_length()-1)
        assert p**mass_cap < 2*lower_power**mass_cap
        assert p**(mass_cap+1) >= 2*lower_power**(mass_cap+1)
        assert 2**kmax > (threshold-1)+1+(kmax+1)
        assert (threshold-1)+kmax+mass_cap < least_val
    print('Multiplicity thresholds independently checked', 236, 836)

    from fermats_raised_collision import WITNESSES, check
    from small_external_supply import high_complements

    # Paths for the additional forced bases. A repeated path asserts a square.
    extra = {
        (19, 1): ((181, 7), (181, 13, 7)),
        (19, 2): ((17, 3), (17, 3)),
        (41, 1): ((29,), (29,)),
        (41, 2): ((137, 3), (137, 23, 3)),
        (41, 3): ((17, 3), (17, 3)),
        (641, 0): ((3,), (107, 3)),
        (641, 1): ((205441, 139, 5), (205441, 739, 5)),
        (6700417, 0): ((3350209, 5, 3), (3350209, 335021, 3)),
        (6700417, 1): ((5,), (4489558797389, 5)),
    }
    cases = {313, 157, 79, 41, 19}
    for (r,t), paths in extra.items():
        check(r, t, paths)
        cases.add(r)
        cases.update(p for path in paths for p in path)
    assert certified_factors(2**32+1) == (641, 6700417)
    assert certified_factors(2**18+1) == (5, 13, 37, 109)
    assert (5**4+1) % 313 == 0 and (313+1) % 157 == 0
    assert (157+1) % 79 == 0 and (79+1) % 5 == 0
    assert (5**8+1) % 17 == 0 and (17+1) % 9 == 0
    for seed_prime, width in ((17, 8), (257, 10)):
        cases.add(seed_prime)
        for t in range(width):
            paths = WITNESSES[seed_prime][t]
            check(seed_prime, t, paths)
            cases.update(p for path in paths for p in path)
    completions = []
    nodes = 0
    for r in sorted(p for p in cases if p > 125):
        count, found = high_complements(r, [(r, 1)], minimum_a=1)
        nodes += count
        completions.extend((r, a, odd) for a, odd in found)
    assert completions == [(257, 8, 1), (65537, 16, 1)]
    print('External-prime complement states and hits', nodes, completions)

    for valuation, paths in enumerate((((3,), (3,)), ((5, 3), (8681, 3)),
                                       ((17, 3), (17, 3)))):
        check(65537, valuation, paths)
    assert high_complements(8681, [(8681, 1)], minimum_a=1) == (27, [])
    assert high_complements(65537, [(65537, 1)], minimum_a=1) == (12, [(16, 1)])
    print('Fourth dyadic class at prime external supply: only a=16, D=65537')
