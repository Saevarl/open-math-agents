"""Check the final five-bad-prime cases when 3^5 is the only repeated odd component."""
from math import isqrt
from four_bad_primes import close_core, search, valuation3


def verify():
    ordinary = []
    special = []
    for q in (11,23):
        for r in range(q+1,402):
            if r%3!=2 or valuation3(r+1)!=1 or any(r%t==0 for t in range(2,isqrt(r)+1)):
                continue
            known = {5,q,r}
            core = close_core(known|{7},[244])
            if core is None:
                continue
            if {p for p in core[0] if p%3==2}!=known:
                assert any(p<r and p not in known and p%3==2 for p in core[0])
                continue
            if (q,r)!=(11,23):
                ordinary.append((q,r,search(core,5,1,r,slots=2)))
                continue
            # v2(a)=1 spends 5; v2(a)=3 spends 257 and its two ancestors.
            for t,slots in [(1,2),(3,1)]:
                seed = 2**(2**t)+1
                extra = close_core(known|{7},[244,seed])
                assert extra is not None
                special.append(search(extra,5,1,r,slots=slots))
            # A prime supplied by the binary seed is unavailable as a parent.
            # Until a candidate could be that prime, reserve one slot.
            special.append(search(core,5,1,r,slots=2,seed_modulus=2**21))
    return ordinary,special


if __name__ == '__main__':
    ordinary,special = verify()
    print('Unrestricted binary exponent:',len(ordinary),'cases,',
          sum(row[2] for row in ordinary),'nodes',max(ordinary,key=lambda t:t[2]))
    print('Remaining (11,23):',special)
