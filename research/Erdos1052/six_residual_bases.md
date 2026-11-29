# Six distinct primes in the odd quotient

Write a unitary perfect number as $n=2^a m$, $m$ odd, and $Q=m/(2^a+1)$. **The complete list for $\omega(Q)\le6$ is $6,60,90,87360$.** The exponents of the odd primes are unrestricted. More generally, for $a\ge23$, after removing any five distinct odd primes from the support of $Q$, the sum of the reciprocals of the remaining distinct primes is greater than $2^{-30}$.

## The five-prime reciprocal estimate

Suppose the outside sum $H$ is at most $2^{-30}$. Deleting four of the reserved primes shows that each of the five must divide $Q$ and have reciprocal greater than $2^{-23}-2^{-30}$. All five are below 9,000,000. [Four-prime deletion bound](five_residual_bases.md)

For any initial segment $J$ of these five primes, retain its components $p^{v_p(n)}$ and all other seed components whose successors have odd part supported on $J$. Here seeds are the primes dividing $2^a+1$. Let $P_J$ be the product of $x/(x+1)$ over retained components. The full product equals $P=(1+2^{-a})/2$. If the missing $k$ reserved primes are all at least $b$, the reciprocal sum of all primes of $Q$ outside $J$ is at most $H'=H+k/b$.

In pruning with $k>0$ we require $b>4k$, so $H'<1/4$; for a full tuple take $H'=H$. The omitted nonseed components cost at most $H'$ in product loss. The omitted seed successors are distinct and have binary part at most four, so they cost at most
$$
 \frac34\left(\prod_{p\in J}\frac p{p-1}\right)\frac{H'}{1-H'}\ \le\ 3H' .
$$
The product over the five smallest odd primes is less than three. Hence $P_J\ge P>1/2$ and $P\ge P_J-4H'$. The checker establishes $P_J>1/2+2^{-22}$ for each completed tuple or uses the stronger threshold $1/2+2^{-22}+4k/b$ on a prefix. This implies $P>1/2+2^{-22}-4H>(1+2^{-23})/2$.

There is also a direct bound for any completion $D$ of a prefix. Put $G=\prod_{p\in D}p/(p-1)$, $L=\prod_{p\in D}p/(p+1)$. Each reserved component contributes at least $p/(p+1)$. Allowing every nonpure seed successor costs at most $3(G-1)/4$ in total reciprocal loss. The possible pure seed 3 contributes at worst $3/4$ if 3 lies outside $D$. Thus $P_D\ge cL(7-3G)/4$ when the right side is positive, with $c=1$ if 3 is in the prefix and $c=3/4$ otherwise. Replacing unknown primes by $b$ gives a lower bound since $p/(p+1)$ increases and $p/(p-1)$ decreases with $p$. This test directly covers a whole range of completed tuples; it does not use the prefix reciprocal loss.

The remaining tests use exact order levels and the capacity of each specified prime exponent as in the preceding certificate. For a prefix with next prime at least $b$, the cutoff for known components is at most $b-1$. Every outside prime dividing $Q$ is at least $b$ (a nonreserved outside prime is at least $2^{30}$). Since an odd divisor of a short even successor $x+1$ is strictly less than $b$, its odd part must be supported on the prefix. For a full tuple, the largest cutoff for component enumeration is $2^{23}$, below the smallest possible outside prime. The checker groups all larger exponents together with a rigorous inverse-factor bound. In each prefix it finds an index with a certificate that covers the entire suffix. Exponential and binary search only choose the index to try; the selected suffix has its own covering test and every earlier candidate gets enumerated. [Reciprocal certificate](six_residual_bases.py) [Exact order and subset checks](five_residual_bases.py)

The end-to-end run visited 8 singleton prefixes, 73 pairs, 734 triples, 15,951 quadruples and 172,694 quintuples. Of those quintuples 106,886 needed the first order-based refinement, 66 needed the second, four needed the third, and one needed the final refinement. The last tuple was $(3,7,17,67,727)$, verified using component cutoff $2^{23}$ and seed-successor cutoff $2^{25}$.

## Exhaustion from the reciprocal bounds

For $a\ge23$ and $\omega(Q)\le6$ the new estimate forces exactly six bases. Their increasing ordering gives bounds $5120,5120,16384,98304,2^{24},2^{30}$, respectively (the primes are strictly below each listed value), by deleting one through five of the least bases and bounding the reciprocals that remain. For odd $p$ the weight $v_2(p^e+1)$ is at most $v_2(p+1)$, so all nonseed components together contribute at most $12+12+14+16+24+30=108$. Every seed contributes at most two. Hence $a+1\le 2\omega(2^a+1)+108$. [Earlier deletion estimates](five_residual_bases.md) [Binary weights of seeds](seed_primes.lean)

For $B=2^a+1$, one has $32^{\omega(B)}\le2^{16}B$. Check the primes below 32 by taking the product of $32/p$ over all small odd primes; every larger prime pays its full factor of 32. Thus $5\omega(B)\le a+17$ and $3(a+1)\le572$, giving $a\le189$. The checker takes the conservative bound 190 and retains the exact seed count at each exponent. The last exponent consistent with the weight bound is 126. The completion search visits 113,918 nodes and verifies the four claimed numbers against the unitary divisor identity. [Lean small-prime product bound](residual_seed_count.lean) [Completion and seed certificates](five_residual_bases.py)

As an independent check of the weight-based pruning, running the same completion search through exponent 195 with the weight bound disabled gives:

| Maximum $\omega(Q)$ | Completion nodes | Values found |
|---|---:|---|
| 6 | 201,798 | $6,60,90,87360$ |
| 7 | 917,052 | $6,60,90,87360$ |
| 8 | 5,831,387 | $6,60,90,87360,146361946186458562560000$ |

These bounded checks are reproducible with the call to the verifier below, from the repository root. They place no restriction on exponents at odd primes. The rows for seven and eight residual bases concern $a\le195$.

~~~sh
PYTHONPATH=research/Erdos1052 python3 -c 'from five_residual_bases import classify; print([classify(195,k,196,0) for k in (6,7,8)])'
~~~
