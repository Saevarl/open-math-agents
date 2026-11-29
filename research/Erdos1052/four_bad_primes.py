"""Exclude four odd prime divisors congruent to 2 mod 3 when 3 alone repeats."""
from fractions import Fraction as Q
from math import gcd, prod, isqrt

from mersenne_one_exception import certified_factors
from three_bad_primes import first_successor, forced_primes, composite
from three_smooth_sources import BINARY, graph, path_product


def valuation3(n):
    count = 0
    while n%3 == 0:
        n //= 3
        count += 1
    return count


def close_core(required, seeds):
    """A prime above 3 may be spent only once, including across different seeds."""
    sources = list(seeds)
    seen = set(required)
    sources.extend(p+1 for p in required)
    spent = set()
    while sources:
        for t in certified_factors(sources.pop()):
            if t <= 3:
                continue
            if t in spent:
                return None
            spent.add(t)
            if t not in seen:
                seen.add(t)
                sources.append(t+1)
    return seen, spent


def candidates(start, available, charge, floor_bad, fixed):
    budget = charge if isinstance(charge,tuple) else (charge,)
    products = [1]
    for p in available:
        products += [p*u for u in products if p*u<=start]
    values = []
    # With no specified charge, allow every positive ternary valuation that
    # can occur in this window. Each positive valuation consumes one slot.
    charges = range(start.bit_length()+1) if None in budget else tuple(sorted({0,*budget}))
    for j in charges:
        for t in products:
            u = t*3**j
            if u>start:
                continue
            shift = (2*start//u).bit_length()-1
            p = (u << shift)-1
            if not start<=p<2*start-1 or p in fixed or p<=3 or composite(p):
                continue
            if p%3 != (2 if j else 1) or (j and p<=floor_bad):
                continue
            values.append((p,j))
    return tuple(sorted(values))


def search(core, exponent, charge, floor_bad, slots=1, seed_modulus=None,
           binary=2**128, exact_exponent=True):
    fixed, spent = core
    start_available = tuple(sorted(fixed-spent))
    numerator = prod(p+1 for p in fixed)
    denominator = prod(fixed)
    power = 3**exponent
    lower_power = power + int(exact_exponent)
    nodes = 0
    prescribed = isinstance(charge,tuple)
    if prescribed:
        budget = charge
    else:
        budget = (charge,)*slots if charge != 0 else ()
    # A reserved binary seed uses a slot of the same charge as its peers.
    assert seed_modulus is None or not prescribed

    def visit(start, available, num, den, options, budget, seed_seen):
        nonlocal nodes
        nodes += 1
        if lower_power*num >= 2*power*den:
            return
        floor = options[0][0] if options else 2*start-1
        mersenne = 2**max(3, floor.bit_length())-1
        if mersenne in fixed:
            mersenne = 2*mersenne+1
        top = (binary+1)*(power+1)*num*(mersenne+1)
        bottom = binary*2*power*den*(mersenne-3)
        for p in available:
            s = first_successor(p,floor)
            top *= s+1
            bottom *= s-1
        if not seed_seen and not budget:
            return
        # A reserved binary seed has already been spent. Only the other
        # vertices need allowances for their descendants.
        for j in (budget if seed_seen else budget[1:]):
            lower = max(floor,floor_bad+1)
            if prescribed:
                lower = max(lower,2*3**j-1)
            top *= lower+1
            bottom *= lower-1
        if not seed_seen:
            lower = max(floor,seed_modulus+1)
            top *= lower+1
            bottom *= lower
        if top < bottom:
            return
        if not options:
            new = 2*start-1
            visit(new,available,num,den,candidates(new,available,budget,floor_bad,fixed),budget,seed_seen)
            return
        (p,paid), *rest = options
        used = gcd(p+1,den)
        next_available = tuple(t for t in available if (p+1)%t)+(p,)
        after = list(budget)
        if paid:
            after.remove(None if None in after else paid)
        remaining = tuple((t,c) for t,c in rest if gcd(t+1,used)==1 and
                          (not c or None in after or c in after))
        next_seen = seed_seen or (p%3==2 and p%seed_modulus==1)
        visit(start,next_available,num*(p+1),den*p,remaining,tuple(after),next_seen)
        visit(start,available,num,den,tuple(rest),budget,seed_seen)

    visit(3,start_available,numerator,denominator,candidates(3,start_available,budget,floor_bad,fixed),budget,seed_modulus is None)
    return nodes


def verify():
    assert forced_primes(2**27+1) is None
    assert 3**41 > 2**64+1 and 3**6 > 402
    assert 1+2+5+40+3 < 64
    y = 32768
    for e in (11,13,19):
        core = {5,7,*forced_primes(3**e+1)}
        bad = {p for p in core if p%3==2}
        if e==19:
            assert len(bad)>=5
            continue
        assert len(bad)==3
        need = e-3-sum(valuation3(p+1) for p in bad)
        forbidden = {p for p in graph(y) if p%3==2 and p not in bad and (p+1)%3**need!=0}
        cap = BINARY*(1+Q(1,3**e))*path_product(y,forbidden,{p for p in core if p<=y})
        assert cap < 2

    seven = []
    for b in (11,17,29,41,47):
        v = 7-sum(valuation3(t+1) for t in (5,23,137,b))
        assert v in (2,3)
        seeds = [3**7+1]
        if v==3:
            seeds.append(2**9+1)
        core = close_core({5,7,23,137,547,b},seeds)
        seven.append(0 if core is None else search(core,7,0,0))

    rows = []
    # The basic prime sieve is independent of the path feasibility filter.
    for q in (11,17,23):
        for r in range(q+1,402):
            if r%3!=2 or any(r%t==0 for t in range(2,isqrt(r)+1)):
                continue
            known = {5,q,r}
            core = close_core(known|{7},[3**5+1])
            if core is None:
                continue
            if {p for p in core[0] if p%3==2} != known:
                # Any other forced bad prime is smaller than r: it is a
                # proper ancestor of q or r, or comes from the fixed seed.
                assert any(p<r and p not in known and p%3==2 for p in core[0])
                continue
            partial = sum(valuation3(t+1) for t in known)
            for j in (4-partial,5-partial):
                if j in (1,2):
                    rows.append((q,r,j,search(core,5,j,r)))
    return seven, rows


if __name__ == '__main__':
    seven, rows = verify()
    print('Exponent 7 cases',seven)
    print('Exponent 5 cases',len(rows),'nodes',sum(row[-1] for row in rows))
    print('Largest case',max(rows,key=lambda row:row[-1]))
