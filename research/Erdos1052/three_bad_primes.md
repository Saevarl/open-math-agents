# A classification when 3 is the only repeated odd prime

**The only unitary perfect number in which 3 is the only repeated odd prime and at most three odd prime divisors are 2 modulo 3 is 90.**

The exponents of both 2 and 3 and the number of odd prime divisors congruent to 1 modulo 3 are unrestricted. The number $90=2\cdot3^2\cdot5$ has unitary divisor sum $3\cdot10\cdot6=180$. The argument combines a published small-exponent classification, finite exact rational bounds, and an exhaustive search on prime divisors. The whole classification is a written proof. [Arithmetic replay](three_bad_primes.py), [Lean verification of four local obstructions](three_bad_primes.lean)

## Five possible triples

Put $a=v_2(n)$ and $e=v_3(n)$. Subbarao, Cook, Newberry and Weber list the possibilities for $a<7$ in Theorem 1: $6,60,90,87360$. Of these, only 90 has 3 as its only repeated odd prime. Suppose $a\ge7$. The earlier bounds rule out $e=2,3,4$ in the absence of other repeated odd primes. [Theorem 1, p. 24](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf), [other repeated primes at low ternary exponents](exceptional_mass.md#the-exponents-2-3-and-4-at-3)

The three-smooth source calculation forces 5 and 7. There are at least three simple primes $2\bmod3$, and the first three are $5,q,r$ with $q\in\{11,17,23\}$ and $q<r\le401$. For each such pair apply the same finite-window calculation with $5,7,q,r$ required, and with every other prime $2\bmod3$ through 32768 forbidden. A pair whose upper bound is below 2 is impossible. The only survivors have $q=11$ and
$$
 r\in\{17,23,47,53,71\}.
$$
Under the hypothesis these are the only three bad primes, including above the enumeration cutoff. [Path calculation and its proof](three_smooth_sources.md), [exact pair enumeration](three_bad_primes.py)

## Recovering the exponent of 3

Taking the 3-adic valuation of the exact unitary balance gives
$$
 e=v_3(2^a+1)+w,\qquad
 w=v_3(6)+v_3(12)+v_3(r+1)\in\{3,4,5\}.
$$
The other odd simple prime successors are prime to 3. If $a$ is even the first term is zero. For odd $a$ it equals $1+v_3(a)$ by lifting the exponent (or by iterating $u^3+1=(u+1)(u^2-u+1)$ for $u\equiv-1\pmod3$).

In the odd case $27\nmid a$. Otherwise $2^{27}+1\mid2^a+1$, forcing its prime divisor 87211. This prime is simple, so its successor $87212=4\cdot21803$ forces the prime 21803. That is a fourth odd prime congruent to 2 modulo 3. It follows that $e\le5+1+2=8$. At $e=6$, the factorization $3^6+1=2\cdot5\cdot73$ forces the simple primes $73,37,19$ in succession; $19+1$ then supplies a second 5. At $e=8$, the factor 193 of $3^8+1$ forces 97, and $97+1=2\cdot7^2$ contradicts simplicity. At $e=7$ the successor chain $3^7+1=4\cdot547$, $547+1=4\cdot137$ forces 137, absent from all five triples. The only remaining value is $e=5$.

## Closing all five cases at exponent 5

At $e=5$, $3^5+1=4\cdot61$ and $61+1=2\cdot31$ force the simple primes 61 and 31. Both are already spent as divisors of successors. The upstream kernel-checked theorem `lower_e5` gives $a\ge262$ from this exact balance. Below we need only $a\ge64$. [Upstream proof of lower_e5](https://github.com/lefttosolve2/open-math-agents/blob/a10b98857f1e833b98a143bdf3006a874ae8f466/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean)

Start with the six primes $5,7,11,r,31,61$ included. Every new prime $p$ is 1 modulo 3. The odd part of $p+1$ is a squarefree product of available simple primes. Once such a parent has been used it cannot divide a later successor. Maintain a window $[u,2u-1)$, starting at $u=3$. Each squarefree product $m$ of currently available primes gives at most one possible $p=2^i m-1$ in this window, with $i\ge1$. A composite witness, a wrong residue, or an already fixed vertex excludes a candidate. A newly included prime cannot be a parent of another prime in the same window since its child is at least $2p-1$. Inclusion and exclusion therefore exhaust the window without introducing unlisted candidates.

Write $S/P$ for the product of $(p+1)/p$ of included simple primes. If $244S\ge486P$, even the binary factor alone makes the full abundancy exceed 2. For the opposite cutoff let $f$ be the smallest remaining candidate, or $2u-1$ if there is none. For each available $t$, let $s_t$ be the first candidate $kt-1\ge f$ with even $k$, residue 1 modulo 3 and no detected composite witness. Any nonempty continuation from $t$ costs at most $(s_t+1)/(s_t-1)$. Every additional root is Mersenne. If $M=2^j-1$ is a lower bound on those unseen dyadic labels (using the first admissible dyadic label from the floor), their combined cost is at most $(M+1)/(M-3)$ by the sum of $2/2^i$ for $i\ge j$. These are upper bounds even if several available parents could reach the same descendant. The branch closes whenever their product, times $(1+2^{-64})(244/243)S/P$, is below 2.

In increasing order of $r$, the five searches close after 10,134, 6,688, 70, 99 and 60 nodes. An independent computation first selected a subset of the small Mersenne roots, bounded all roots from exponent 61 onward together, and then generated individual successors in increasing order. It used a weaker path weight and exact integer comparisons. It closed after 66,700, 39,805, 2,988, 3,656 and 2,464 nodes. The dyadic-window method follows the project work of @adammcarter and @aroth01. [Primary replay](three_bad_primes.py), [earlier search method](three_seven_search.md)

Thus every further unitary perfect number with 3 as its sole repeated odd prime must have at least four simple odd prime divisors congruent to 2 modulo 3. This leaves open both the rest of that family and the original finiteness conjecture.
