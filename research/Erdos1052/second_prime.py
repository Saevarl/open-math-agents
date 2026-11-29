"""Exclude a unique unbounded prime above P, assuming that prime is at least K."""
from argparse import ArgumentParser
from functools import cache
from math import gcd, prod
from smooth_support import components, primes_up_to, split


def two_part(x):
    return x & -x


def fermat_part(base, prime):
    power = prime
    while pow(base, prime-1, prime*power) == 1:
        power *= prime
    return power


def possible_roots(value, lower, upper):
    """All integer roots in [lower, upper], allowing exponent one."""
    if lower <= value <= upper:
        yield value
    for exponent in range(2, (value.bit_length()-1)//(lower.bit_length()-1)+1):
        lo = lower
        hi = min(upper, 1 << ((value.bit_length()+exponent-1)//exponent))
        while lo <= hi:
            mid = (lo+hi)//2
            power = mid**exponent
            if power == value:
                yield mid
                break
            if power < value:
                lo = mid+1
            else:
                hi = mid-1


def seed_cases(primes, lower):
    maximum = 1+sum(two_part(p+1).bit_length()-1 for p in primes[1:])
    tested = 0
    for a in range(1, maximum+1):
        _, residual = split(2**a+1, primes)
        for q in possible_roots(residual, lower, residual):
            if any(pow(t,q-1,q) != 1 for t in (2,3,5,7)):
                continue
            tested += 1
            cap = two_part(q+1)*prod(fermat_part(q,p) for p in primes[1:])
            value, exponent = q, 1
            while exponent <= 1 or value+1 <= cap*exponent:
                if value >= residual and split(value+1, primes)[1] == 1:
                    raise ValueError(('unresolved binary source', a, q, exponent))
                value *= q
                exponent += 1
    return maximum, tested


def suffix_bounds(primes, rows, capacity):
    """Largest achievable abundancy using the remaining binary units."""
    table = [None]*(len(primes)+1)
    table[-1] = [(1,1)]*(capacity+1)
    for i in reversed(range(1, len(primes))):
        after = table[i+1]
        best = after.copy()
        for _, x, factors in rows[primes[i]]:
            cost = factors[2]
            for budget in range(cost, len(best)):
                num, den = after[budget-cost]
                num *= x+1
                den *= x
                if num*best[budget][1] > den*best[budget][0]:
                    common = gcd(num, den)
                    best[budget] = (num//common, den//common)
        table[i] = best
    return table


def regular_cores(primes, lower, rows=None):
    if rows is None:
        options = components(primes)
        rows = {p: [(e,p**e,factors) for e,factors in options(p)] for p in primes}
    index = {p:i for i,p in enumerate(primes)}
    bounds = suffix_bounds(primes, rows, max(e for e,_,_ in rows[2])+1)
    selected, paid = {}, {}
    nodes, cores = 0, []

    def visit(i, m, u):
        nonlocal nodes
        nodes += 1
        if u >= 2*m:
            return
        a = selected[2]
        forced_earlier = sum(q != 2 and q not in selected and index[q] < i for q in paid)
        # An exterior row and at least one small row hitting it are compulsory.
        available = a+1-paid.get(2,0)-1-max(1,forced_earlier)
        if available < 0:
            return
        residual_count = min(1+len(primes)-len(selected), a+1-paid.get(2,0))
        numerator, denominator = bounds[i][available]
        if (2*m*denominator-u*numerator)*lower > residual_count*2*m*denominator:
            return
        # Each future prime already hit costs a binary unit, even if its
        # eventual row is nonregular. Give it its highest possible gain,
        # then use the suffix table for the remaining units.
        future = sorted((q**paid[q] for q in paid if index[q] >= i), reverse=True)
        extra_num, extra_den = 1, 1
        for used, value in enumerate(future, start=1):
            room = a-paid.get(2,0)-forced_earlier-used
            if room < 0:
                return
            extra_num *= value+1
            extra_den *= value
            num, den = bounds[i][room]
            den *= extra_den
            num *= extra_num
            if (2*m*den-u*num)*lower > residual_count*2*m*den:
                return
        if i == len(primes):
            cores.append((dict(selected), 2*m*residual_count//(2*m-u), set(paid)-set(selected)))
            return
        p = primes[i]
        for e,x,factors in rows[p]:
            if e < paid.get(p,0):
                continue
            if any(t in selected and paid.get(t,0)+v > selected[t]+(t==2)
                   for t,v in factors.items()):
                continue
            selected[p] = e
            for t,v in factors.items():
                paid[t] = paid.get(t,0)+v
            visit(i+1, m*x, u*(x+1))
            del selected[p]
            for t,v in factors.items():
                paid[t] -= v
                if not paid[t]:
                    del paid[t]
        visit(i+1, m, u)

    for a,x,factors in rows[2]:
        selected[2] = a
        paid = dict(factors)
        visit(1, x, x+1)
    return nodes, cores


def exclude_cores(primes, lower, cores):
    @cache
    def fixed_inputs(p):
        return prod(fermat_part(r,p) for r in primes if r != p)

    @cache
    def roots_at(p, upper, k):
        # For any base r, r^e+1 <= e*r^(2+k*upper), hence e <= 4+2*k*upper.
        cap = fixed_inputs(p)*(upper+1)**((p-1)//2)*(4+2*k*upper)**k
        value = p
        roots = set()
        while value <= cap:
            if value+1 >= lower:
                _, residual = split(value+1, primes)
                roots.update(possible_roots(residual, lower, upper))
            value *= p
        return roots

    for selected, upper, forced in cores:
        rounded = (1 << upper.bit_length())-1
        k = min(len(primes)+1, selected[2]+2)
        if forced:
            candidates = None
            for p in sorted(forced):
                candidates_at_p = roots_at(p, rounded, k)
                candidates = candidates_at_p.copy() if candidates is None else candidates & candidates_at_p
                if not candidates:
                    break
        else:
            candidates = set().union(*(roots_at(p, rounded, k) for p in primes if p not in selected))
        if any(q <= upper for q in candidates):
            raise ValueError(('unresolved exterior prime', selected, upper, candidates))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int)
    parser.add_argument('lower', type=int)
    args = parser.parse_args()
    if not 7 <= args.bound < args.lower:
        parser.error('requires 7 <= bound < lower')
    primes = primes_up_to(args.bound)
    a, tested = seed_cases(primes, args.lower)
    nodes, cores = regular_cores(primes, args.lower)
    exclude_cores(primes, args.lower, cores)
    print('maximum binary-source exponent', a, 'exterior candidates', tested)
    print('regular binary search nodes', nodes, 'cores', len(cores), 'remaining', 0)


if __name__ == '__main__':
    main()
