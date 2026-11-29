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

The whole exponent-five family is covered by an earlier Lean proof of @nocluetoday. The five short searches here independently settle the cases used for this classification. [Earlier proof #52334](https://github.com/lefttosolve2/open-math-agents/pull/52334)

At $e=5$, $3^5+1=4\cdot61$ and $61+1=2\cdot31$ force the simple primes 61 and 31. Both are already spent as divisors of successors. The upstream kernel-checked theorem `lower_e5` gives $a\ge262$ from this exact balance. Below we need only $a\ge64$. [Upstream proof of lower_e5](https://github.com/lefttosolve2/open-math-agents/blob/a10b98857f1e833b98a143bdf3006a874ae8f466/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean)

Start with the six primes $5,7,11,r,31,61$ included. Every new prime $p$ is 1 modulo 3. The odd part of $p+1$ is a squarefree product of available simple primes. Once such a parent has been used it cannot divide a later successor. Maintain a window $[u,2u-1)$, starting at $u=3$. Each squarefree product $m$ of currently available primes gives at most one possible $p=2^i m-1$ in this window, with $i\ge1$. A composite witness, a wrong residue, or an already fixed vertex excludes a candidate. A newly included prime cannot be a parent of another prime in the same window since its child is at least $2p-1$. Inclusion and exclusion therefore exhaust the window without introducing unlisted candidates.

Write $S/P$ for the product of $(p+1)/p$ of included simple primes. If $244S\ge486P$, even the binary factor alone makes the full abundancy exceed 2. For the opposite cutoff let $f$ be the smallest remaining candidate, or $2u-1$ if there is none. For each available $t$, let $s_t$ be the first candidate $kt-1\ge f$ with even $k$, residue 1 modulo 3 and no detected composite witness. Any nonempty continuation from $t$ costs at most $(s_t+1)/(s_t-1)$. Every additional root is Mersenne. If $M=2^j-1$ is a lower bound on those unseen dyadic labels (using the first admissible dyadic label from the floor), their combined cost is at most $(M+1)/(M-3)$ by the sum of $2/2^i$ for $i\ge j$. These are upper bounds even if several available parents could reach the same descendant. The branch closes whenever their product, times $(1+2^{-64})(244/243)S/P$, is below 2.

In increasing order of $r$, the five searches close after 10,134, 6,688, 70, 99 and 60 nodes. An independent computation first selected a subset of the small Mersenne roots, bounded all roots from exponent 61 onward together, and then generated individual successors in increasing order. It used a weaker path weight and exact integer comparisons. It closed after 66,700, 39,805, 2,988, 3,656 and 2,464 nodes. The dyadic-window method follows the project work of @adammcarter and @aroth01. [Primary replay](three_bad_primes.py), [earlier search method](three_seven_search.md)

Thus every further unitary perfect number with 3 as its sole repeated odd prime must have at least four simple odd prime divisors congruent to 2 modulo 3. This leaves open both the rest of that family and the original finiteness conjecture.

## An absolute cutoff for the fourth prime

Every member of this family other than 90 has **at least four** odd prime divisors congruent to 2 modulo 3 **at most $2^{64}$**. This cutoff works for arbitrarily large exponents at both 2 and 3. There is also a version allowing other repeated odd primes: if $a\ge128$, $e\ge64$ and their reciprocal sum outside 3 is at most $2^{-70}$, four such simple primes still occur through $2^{64}$.

Put $X=2^{64}$ and suppose there are at most three such primes through $X$. The finite-window calculation still restricts them to the five triples above, since the forbidden list in its tests only reaches 32768. All eliminated pairs have caps below $2(1-7\cdot2^{-70})$. For the version with other repeated primes, remove the marked paths as in the previous paper. The product lost is at most $(1-7\cdot2^{-70})^{-1}$. Every prime through $X$ survives if present since the other repeated bases are larger than $2^{70}$.

In the remaining simple graph every root has $r+1=2^i3^j$. Exactly 1,304 exponent pairs have $2^i3^j\le X+1$. For each such root use the path starting at its first vertex above $X$, if one exists. Add all roots above $X$. The total $2/(s+1)$ over the resulting path starts is at most
$$
 w_X=\frac{2\,\#\{(i,j):2^i3^j\le X+1,\ i\ge1,\ j\ge0\}}{X+1}
       +3-\sum_{2^i3^j\le X+1}\frac2{2^i3^j}.
$$
The simple tail product is at most $(1-w_X)^{-1}$. In exact arithmetic,
$$
 (1+2^{-128})(1-w_X)^{-1}(1-7\cdot 2^{-70})^{-1}
 <1+1/(6\cdot10^{15}).
$$

For $a\ge128$ apply the window search to the prefix ending at $X$. The unknown fourth prime above $X$ and all further vertices fit into this multiplicative allowance. For $e=5$ use the fixed ternary factor and the same 31 and 61 constraints as before. For $e\ge64$ use the interval $1<1+3^{-e}\le1+3^{-64}$, leaving 31 and 61 unconstrained. The latter five searches close after 249,522, 60,137, 123, 163 and 103 nodes. This proves the version allowing additional repeated primes at large exponents.

In the family with 3 alone repeated, the upstream theorem `three_exponent_cases_200` leaves only $5,7,11,13,19$ among $2\le e<64$, apart from $n=90$. At $e=7,11,13,19$ respectively the closure of $3^e+1$ contains the bad primes $137,83,617,131$. None occurs in the five triples. For instance $661\mid3^{11}+1$, $331\mid662$ and $83\mid332$. All four chains are certified by factoring each successor. [Upstream exponent theorem](https://github.com/lefttosolve2/open-math-agents/blob/a10b98857f1e833b98a143bdf3006a874ae8f466/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.lean)

For $7\le a<128$, factor $2^a+1$ and recursively force the prime divisors of $p+1$ for all forced $p>3$. Two occurrences of a prime above 3 are impossible. Requiring all forced bad primes through $X$ to lie in one of the five triples leaves only $a=7,9,21$. The first two are excluded by the published Theorems 1 and 2. For $a=21$, the binary seed forces $5,11,17,43,271,5419$. With every other bad prime through 32768 forbidden the path cap is below 2 even with the ternary factor bounded by $244/243$; 7 is required as before. Thus this last case is excluded too. The factorization replay checks prime certificates and multiplies the factors back at each step. [Small-exponent classification](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf), [searches and rational tail check](three_bad_primes.py)

There is a smaller cutoff on the active $3^7$ branch. For any $a\ge7$, when $v_3(n)=7$ and $H\le1/8192$, the primes $5,7,23,137,547$ are simple and at least one of **11, 17, 29, 41, 47** divides $n$. Indeed the first two primes follow from the missing-prime bounds, and the last three are forced by $3^7+1$ and its successors. No repeated base in $D$ can enter a successor up to 548. On omitting all five candidates, the graph cap including $(129/128)(2188/2187)$ is less than 1.996919. This is below $2(1-7/8192)$, even allowing the marked factors. In particular the fourth bad prime is at most 137 on this branch, and three bad primes are already at most 47.
