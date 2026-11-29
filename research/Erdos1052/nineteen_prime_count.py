"""Check prime counts for every ternary exponent that is an odd multiple of 19."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import isqrt

from four_bad_primes import close_core, search, valuation3
from mersenne_one_exception import certified_factors
from three_smooth_sources import graph, path_product


SEED = 3**19+1
CUTOFF = 32768
SCALE = 2**16
BASE = (1+Fraction(1,SCALE))*(1+Fraction(1,3**19))
ANCHORS = {5,7,11,13,23,31,131,389,2851,101917}


def bound(extra, forbidden):
    core = close_core(set(extra), [SEED])
    if core is None:
        return 0
    fixed, spent = core
    if fixed & forbidden:
        return 0
    # A small vertex cannot use a parent already spent on a different successor.
    owner = {q:0 for q in certified_factors(SEED) if q>3}
    for p in fixed:
        owner.update({q:p for q in certified_factors(p+1) if q>3})
    assert set(owner)==spent
    excluded = forbidden | {p for p, row in graph(CUTOFF).items()
                            if any(t in owner and owner[t]!=p for t in row)}
    return BASE*path_product(CUTOFF, excluded, {q for q in fixed if q<=CUTOFF})


def verify():
    fixed, spent = close_core(set(), [SEED])
    assert fixed == spent == ANCHORS
    assert sum(((p+1)&-(p+1)).bit_length()-1 for p in fixed)==21
    assert (1+Fraction(1,2**22))/(1-Fraction(7,2**19)) < 1+Fraction(1,SCALE)
    assert 17 not in fixed and bound(set(), {17}) < 2
    # An odd multiple of 9 in the binary exponent forces 19 via 2^9+1,
    # duplicating the prime 5 in 19+1 and 389+1.
    assert close_core(set(), [SEED,2**9+1]) is None
    forced_bad = {p for p in fixed|{17} if p%3==2}
    assert forced_bad == {5,11,17,23,131,389}
    choices = {q for q in graph(CUTOFF) if q%3==2 and q<=401 and q not in forced_bad}
    viable = []
    for k in range(3):
        for rest in combinations(sorted(choices),k):
            extra = {17,*rest}
            if bound(extra, choices-set(rest)) >= 2:
                viable.append(rest)
    assert viable == [(47,53),(47,71),(53,71),(53,107)]
    nodes = []
    for pair in viable:
        core = close_core({17,*pair},[SEED])
        nodes.append(search(core,19,None,401,slots=1,binary=SCALE,exact_exponent=False))
    # Check the small ternary charges independently of the graph's prime table.
    charges = {}
    for q in range(5,402,2):
        if q%3!=2 or any(q%d==0 for d in range(2,isqrt(q)+1)):
            continue
        if valuation3(q+1)>=2 and close_core({17,q},[SEED]) is not None:
            charges[q] = valuation3(q+1)
    assert charges == {17:2,53:3,71:2,107:3}
    assert 10 + sum(j-1 for j in charges.values()) + 2 < 19
    return nodes


def eleven():
    # Below this binary cutoff the whole seed closure is still in the
    # range where all primes above 3 are simple.
    h = Fraction(1,2**72)
    assert 2**67+1 < 1/h and max(ANCHORS) < 1/h
    for a in range(1,68):
        core = close_core({17},[SEED,2**a+1])
        if core is not None:
            spent_two = 2 + sum(((p+1)&-(p+1)).bit_length()-1 for p in core[0])
            assert spent_two > a+1
    restoration = (1+Fraction(1,2**68))/(1-7*h)
    assert restoration < 1+Fraction(1,2**64)

    fixed_bad = {p for p in ANCHORS|{17} if p%3==2}
    choices = {p for p in graph(CUTOFF) if p<=401 and p%3==2 and p not in fixed_bad}
    viable = {p for p in choices if close_core({17,p},[SEED]) is not None}
    typed_nodes = []
    nine_small = []
    for count in (2,3):
        slots = 4-count
        for group in combinations(sorted(viable),count):
            if bound({17,*group},choices-set(group))<2:
                continue
            core = close_core({17,*group},[SEED])
            w = sum(valuation3(p+1) for p in core[0])
            if count==3:
                # Repeat, or a missing path with a very large ternary charge.
                for exponent in (19,57):
                    nine_small.append(search(core,exponent,0,401,binary=2**48,
                                             exact_exponent=exponent==19))
            else:
                assert w<=13
            for charges in combinations_with_replacement(range(1,20-w),slots):
                if 0 <= 19-w-sum(charges) <= 2:
                    typed_nodes.append(search(core,19,charges,401,binary=2**64))
    # At exponent at least 57 one large bad vertex can be deleted with its
    # descendants before using the eight- or nine-small-prime certificate.
    for j,scale in ((21,SCALE),(40,2**48)):
        first = 2*3**j - 1
        assert restoration*Fraction(first+1,first-1) < 1+Fraction(1,scale)
    assert len(typed_nodes)==123 and len(nine_small)==58
    return sum(typed_nodes),sum(nine_small)


if __name__=='__main__':
    print('Large ninth-prime cases',verify())
    print('Tenth-prime charge and deletion nodes',eleven())
