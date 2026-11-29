"""Reciprocal certificates for five deleted bases and exact six-base completion."""
from math import prod

from five_residual_bases import classify, refined_bound
from four_residual_bases import SCALE, ceil_ratio, separates
from smooth_support import primes_up_to

GAP = SCALE//2**22


def crude_bound(prefix, base, missing):
    """Bound all completed sets whose remaining bases are at least base."""
    numerator = prod(prefix)*base**missing
    abundancy_den = prod(p+1 for p in prefix)*(base+1)**missing
    geometric_den = prod(p-1 for p in prefix)*(base-1)**missing
    pure_num, pure_den = (1,1) if 3 in prefix else (3,4)
    return (SCALE*pure_num*numerator*(7*geometric_den-3*numerator)
            > (SCALE//2+GAP)*pure_den*abundancy_den*4*geometric_den)


def check_quintuples():
    primes = primes_up_to(9000000)[1:]
    visits = [0]*6
    precisions = [(4096,32768), (65536,262144), (262144,1048576), (8388608,33554432)]
    refined = [0]*len(precisions)
    def visit(prefix,start):
        visits[len(prefix)] += 1
        missing = 5-len(prefix)
        if missing == 0:
            if separates(prefix,GAP):
                return
            for i,(short,limit) in enumerate(precisions):
                refined[i] += 1
                if refined_bound(prefix,GAP,short,limit):
                    return
            raise ValueError(('unresolved quintuple',prefix))
        if start == len(primes):
            return

        def covers(index):
            p = primes[index]
            if crude_bound(prefix,p,missing):
                return True
            if p <= 4*missing:
                return False
            gap = GAP+ceil_ratio(4*missing*SCALE,p)
            if separates(prefix,gap,min(256,p-1)):
                return True
            return bool(prefix) and refined_bound(prefix,gap,min(4096,p-1))

        if covers(start):
            return
        step = 1
        while start+step < len(primes) and not covers(start+step):
            step *= 2
        lo, hi = start+step//2, min(start+step,len(primes))
        while lo+1 < hi:
            mid = (lo+hi)//2
            if covers(mid):
                hi = mid
            else:
                lo = mid
        for i in range(start,hi):
            visit(prefix+(primes[i],),i+1)

    visit((),0)
    return visits, refined


if __name__ == '__main__':
    print('prefixes and refinement passes:', *check_quintuples(),flush=True)
    visits, solutions = classify(190,6,23,108)
    assert solutions == [6,60,90,87360]
    print('completion nodes and solutions:', visits, solutions)
