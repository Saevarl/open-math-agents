"""Stability checks for four odd prime divisors congruent to 2 modulo 3."""
from fractions import Fraction as Q
from math import isqrt
from four_bad_primes import close_core, valuation3, search
from three_smooth_sources import BINARY, graph, path_product


def verify():
    h = Q(1,2**160)
    assert (1+Q(1,2**256))/(1-7*h) < 1+Q(1,2**128)
    assert 3**63+2 < 2**160 and 2**27+2 < 2**160
    viable = []
    for e in range(5,64):
        core = close_core({5,7},[3**e+1])
        if core is not None and sum(p%3==2 for p in core[0])<=4:
            viable.append(e)
    assert viable==[5,7,11,13]
    for e in (11,13):
        core = close_core({5,7},[3**e+1])[0]
        bad = {p for p in core if p%3==2}
        k = e-3-sum(valuation3(p+1) for p in bad)
        forbidden = {p for p in graph(32768) if p%3==2 and p not in bad and (p+1)%3**k!=0}
        assert BINARY*(1+Q(1,3**e))*path_product(32768,forbidden,{p for p in core if p<=32768})<2*(1-7*h)
    extra = []
    for q in (11,17,23):
        for r in range(q+1,402):
            if r%3!=2 or any(r%t==0 for t in range(2,isqrt(r)+1)):
                continue
            if sum(valuation3(p+1) for p in (5,q,r))!=5:
                continue
            known = {5,q,r}
            core = close_core(known|{7},[244])
            if core is None or {p for p in core[0] if p%3==2}!=known:
                continue
            extra.append(search(core,5,0,r))
    return len(extra),sum(extra)


if __name__=='__main__':
    print('Additional zero-budget cases and nodes',verify())
