# Unitary perfect numbers with squarefree quotient coprime to the seed

Let $n=2^a BQ$ be unitary perfect, with $B=2^a+1$ and $BQ$ odd. The unitary divisor identity implies $B$ divides the odd part. If $Q$ is squarefree and $\gcd(B,Q)=1$, then **$n=6,60$, or $87360$.** The prime powers in $B$ and the number of primes in $Q$ are unrestricted.

More generally write $e_p=v_p(n)$ and define
$$
 J=\{p\text{ odd prime}:e_p>\max(1,v_p(B))\},\qquad H=\sum_{p\in J}1/p.
$$
The conditions on $Q$ are equivalent to $J=\varnothing$. For odd $a\ge5$ one has $H>1/512$. For odd $a\ge7$ the bound is $1/80$, and for odd $a\ge11$ it is $1/60$. For even $a\ge10$ one has $H>2^{-15}$ whenever some prime $p\mid B$ has $p^{e_p}\equiv2\pmod3$. Consequently a solution with even $a\ge10$ and $H\le2^{-15}$ must have a seed prime $p\equiv2\pmod3$ with $v_p(B)$ odd and $e_p$ even and strictly larger than $v_p(B)$.

The path partition and the small Mersenne cases come from S. W. Graham's classification for squarefree odd parts. Here full seed prime powers can end the paths. The proof also allows larger exponents away from the seed and bounds their effect in terms of $H$. The forest argument is a written proof. Lean checks the growth estimate, the auxiliary integer exclusions, and all case inequalities. [Graham, 1989](https://www.fq.math.ca/Scanned/27-4/graham.pdf) [Path growth](divisor_paths.lean) [Finite Lean certificates](squarefree_quotient.lean)

The same forest also gives a second exact classification. Define the odd integer
$$
 C=\prod_{p\in J}p^{e_p-\max(1,v_p(B))}.
$$
**The only solution with $C=3$ is $90$.** Thus the complete list for $C\le3$ is $6,60,90,87360$. For arbitrary $C$, the pair $(a,C)$ determines at most one solution. The latter uniqueness statement is proved for the original predicate by the Lean theorem `eq_of_excessProduct`.

When $a$ is odd, the next possible excess product, $C=5$, is excluded by a short-component certificate and a third forced occurrence of 5. [Odd binary exponent with excess product five](odd_excess_five.md)

A subsequent adaptive search proves the uniform bound $H>2^{-39}$ apart from the three solutions with empty raised set. It also excludes excess products five and seven at all binary exponents. [Uniform reciprocal bound and the classification through seven](raised_forest.md)

## The paths and the loss from the deleted edges

The product of the odd successors $p^{e_p}+1$ is $2^{a+1}Q$. Make the full odd components $x=p^{e_p}$ the vertices. From each $x$ draw an edge to each odd prime dividing $x+1$, omitting targets in $J$. Each remaining target $t$ divides $Q$ and has $e_t=1$, $t\nmid B$: if $t\mid B$, there is no exponent in excess of $v_t(B)$, so $t\nmid Q$. Each remaining target occurs exactly once across all odd successors. Its vertex is $t$ and $x\ge2t-1$. Consequently the graph is a forest, and following the incoming edge upwards from a vertex, when it exists, gives a unique path of increasing components. A seed component or a component based in $J$ has no incoming edge.

Every vertex lies above a leaf. Order the leaves with the Mersenne leaves first, in increasing order. For each leaf take its upward path until it first reaches a vertex already assigned, excluding that vertex. These paths partition all components. From any starting component $r$ their total abundancy is at most $C(r)=(r+1)/(r-1)$. Indeed the $i$th component, indexed from zero, is at least $1+2^i(r-1)$, and the product of $1+1/(1+2^i(r-1))$ telescopes to $C(r)$ in the limit.

A leaf with $x+1=2^j$ is a simple Mersenne prime. For even $e>0$, $p^e+1\equiv2\pmod8$ and exceeds two. For odd $e>1$, $(p^e+1)/(p+1)$ is odd and greater than one. A leaf of the other kind has $x+1=2^i u$ with $i\ge1$ and $u>1$ supported on $J$. Its inverse path factor is at least $1-2/(x+1)$. Each $x+1$ is distinct, so the total loss from these leaves in the inverse product is at most
$$
 \sum_{x}2/(x+1)\le 2\left(\prod_{p\in J}(1-1/p)^{-1}-1\right)\le 2H/(1-H)
$$
when $H<1$. Here the sum over $i$ is geometric, and $\prod_{p\in J}(1-1/p)\ge1-H$. Thus a bound $V$ for the product from the binary component and the Mersenne paths gives total abundancy at most $V/(1-2H/(1-H))$ whenever this denominator is positive. The required total is two.

For Mersenne leaves $r=2^j-1\ge8191$, $j\ge13$ is odd. Below 8191 the only possibilities are $3,7,31,127$ since a Mersenne prime has prime exponent and $23\mid2^{11}-1$. The inverse of $C(r)$ is $1-2^{1-j}$. Summing $2^{1-j}$ over odd $j\ge13$ bounds the product of these large paths by $L=3072/3071$. The rough bound for all paths from 127 upwards is $(64/63)L$.

For an arbitrary excess product $C$, the same forest gives a uniform error bound for truncating the component product. Let $U_X$ be the product of $x/(x+1)$ over odd components $x\le X$, and let $P=(1+2^{-a})/2$ be the full inverse odd abundancy. For integer $X\ge2$,
$$
 0\le U_X-P\le\frac{2(\Omega(C)+\omega(C)+\lfloor\log_2(X+1)\rfloor)+4}{X+1}.
$$
Here $\Omega$ counts prime factors with multiplicity and $\omega$ counts distinct primes. Each leaf created by deleting edges consumes at least one occurrence at a prime of $J$. Across all odd successors these primes have total capacity at most $\Omega(C)+\omega(C)$: a raised seed contributes exactly its exponent increment to $Q$, and a raised nonseed contributes that increment plus one. Each such path and each Mersenne path starting at or below $X$ loses at most $2/(X+1)$ in inverse product beyond its first omitted vertex. The remaining Mersenne paths lose at most $\sum_{2^j>X+1}2/2^j<4/(X+1)$. Adding these losses bounds $U_X-P$ since $U_X\le1$. This estimate remains uniform when the bases of all the raised primes vary.

The largest odd component is at most $\max(BC,C^2)$. An unraised simple nonseed prime has a larger supplier, so a largest component is a seed or a raised nonseed. A seed component is at most $BC$ and a raised nonseed $p$ contributes $p^{e_p-1}$ to $C$ with $e_p\ge2$. Since there are at most $a+1$ odd components, $n\le2^a\max(BC,C^2)^{a+1}$.

## Odd binary exponents

Suppose $a$ is odd and $H$ is at most the claimed threshold. Then $3\mid B$ and $3\notin J$. If 3 is a leaf, its path stops at once, since it belongs to the seed. If the seed exponent of 3 exceeds one, there is no leaf of value 3. In either event the binary component and Mersenne paths contribute at most
$$
 (1+2^{-a})(4/3)(4/3)(16/15)(64/63)L.
$$
The factors permit leaves 3, 7, 31, 127 and the large leaves respectively. At $a\ge5,7,11$ the strict inequalities in `odd_caps` put this below $2(1-2H/(1-H))$ under the three proposed upper bounds for $H$.

## Even binary exponents

Suppose $a\ge10$ is even, $H\le2^{-15}$, and some seed component $x=p^{e_p}$ is $2\bmod3$. All seed bases are $1\bmod4$ since $2^a\equiv-1\pmod p$ and $a$ is even. Thus $x\equiv5\pmod{12}$. Since $3\mid x+1$ and $3\notin J$, the component 3 occurs simply, and its unique parent is the seed component $x$. The value 17 is impossible since $9\mid18$. If $x\ge29$, the entire path from 3 costs at most $(4/3)(30/29)$. Bounding all other paths as in the odd case proves the contradiction by `path_caps`. It remains to treat $x=5$. Here the path from 3 consists of exactly 3 and 5.

Every prime in $J$ is at least 32768, and every leaf created by deleting an edge is at least 65535. In the small-component tests below no successor can have a deleted odd factor. A second odd child at a proposed new path vertex leads down to a different leaf. If that leaf is an earlier Mersenne prime, the vertex has already been assigned to its path. Otherwise the extra child is at least the smallest possible later leaf, since component sizes decrease downwards.

In particular the second assigned component above 127, if present, is at least 32511. A second odd child from a later leaf is at least 8191, forcing a still larger component. Below the proposed threshold the only candidates are $127\cdot2^i-1$ for $1\le i\le7$. Each has two distinct prime factors. This gives the sharper bound $S=(128/127)(16256/16255)L$ for the paths from 127 upwards. Put $E=(1025/1024)(4/3)(6/5)$. The following cases exhaust the possibilities. A component value denotes an entire prime power.

| Components present | Upper bound for binary component and Mersenne paths | Reason |
|---|---|---|
| 7 absent | $E(16/15)(64/63)L$ | The path from 31 costs at most $16/15$. |
| 7 present, 13 absent | $E(8/7)(112/111)(16/15)S$ | The next assigned vertex above 7 is at least 223. Another odd child must be at least 31. The smaller dyadic candidates besides 13 are 27, 55 and 111; each uses an occupied base or has two prime divisors. |
| 7 and 13 present, 103 absent | $E(8/7)(14/13)(832/831)S$ | The successor of 13 is 14, and the component 31 is excluded by excess abundancy of $3,5,7,13,31$. The next vertex after 13 is at least 1663. Another odd child must be at least 127. Of the smaller dyadic candidates besides 103, 25 uses the occupied base 5 and the others have multiple prime factors. |
| 7, 13 and 103 present | $E(8/7)(14/13)(104/103)(412/411)L$ | The successor of 103 is 104. Both 31 and 127 are excluded by excess abundancy. A next vertex below 823 would be 205, 411 or 617. The first two have multiple prime divisors and the last would consume 3 a second time. |

The Lean certificate checks that every tabulated bound is strictly below $2(1-2/32767)$, including the preliminary $x\ge29$ case. This proves the even-exponent estimate. If every seed component is $1\bmod3$, then $B\equiv2\pmod3$ forces a prime $p\equiv2\pmod3$ with $v_p(B)$ odd. Its actual exponent must be even and $e_p\ge v_p(B)$, proving the stated necessary condition.

For instance, if $a\equiv2\pmod4$ and $v_5(a)$ is even, then $H>2^{-15}$ for $a\ge10$. Otherwise $5\notin J$ and lifting the exponent gives $e_5=v_5(2^a+1)=1+v_5(a)$ odd, so the even-exponent estimate applies. If $a\equiv4\pmod8$ and $v_{17}(a)$ is even, at least one of 3 and 17 belongs to $J$. Indeed the seed valuation is $1+v_{17}(a)$; if 17 has that odd exponent then its successor is divisible by 9. Since $3\nmid B$, this forces 3 into $J$.

More generally the even-exponent obstruction yields a finite divisor search. Assume $H\le 2^{-15}$ and start with $d=2^{v_2(a)}$. At every stage $d\mid a$ with $a/d$ odd, and $2^d+1\equiv2\pmod3$. Select any prime $q\equiv2\pmod3$ occurring to odd exponent in $2^d+1$. If $q\notin J$, its actual exponent equals $v_q(B)$ and must be even. The lifting formula
$$
 v_q(B)=v_q(2^d+1)+v_q(a/d)
$$
then forces $q\mid a/d$, permitting the replacement $d\gets dq$. This continues for at most $\Omega(a/2^{v_2(a)})$ replacements before reaching a prime in $J$. Each selected $q$ is at most $2^d+1$, giving an effective bound on some raised prime in terms of $v_2(a)$ and the number of odd factors of $a$ counted with multiplicity. This reduction still allows both parameters to grow.

## How often the reciprocal sum can be small

For $Y\ge32768$, let $E_Y$ consist of binary exponents $a\ge10$ attained by at least one unitary perfect number with $H\le1/Y$. The upper natural density of $E_{32768}$ is **less than $109/2000$**, and
$$
 \overline{d}(E_Y) = O\!\left(\frac{\log\log Y}{\log Y}\right).
$$
The denominator for density here counts *all positive integer* exponents. The estimate gives no lower bound for how many exponents support any solutions.

Every exponent in $E_Y$ is even. Below $Y$ all seed primes have their default exponent, and every seed prime $q\equiv2\pmod3$ has even valuation in $B$. Fix $t=v_2(a)\ge1$ and start at $d=2^t$. As long as $d\le z=\log_2(Y-2)$, choose the least prime $q\equiv2\pmod3$ with odd valuation in $2^d+1$. Such a prime exists and $q\le2^d+1<Y$. The divisor step forces $dq\mid a$. Each choice depends only on $d$, so every exponent in this stratum is divisible by the *same* final $d>z$. The loop ends since $d$ grows by a factor of at least three. For the at most $\lfloor\log_2 z\rfloor$ strata starting at $2^t\le z$, each contributes at most $A/z$ integers up to $A$. All larger strata together consist of multiples of $2^{\lfloor\log_2 z\rfloor+1}$ and also contribute at most $A/z$. This gives the claimed uniform bound.

At $Y=32768$ take the successive pairs $(d,q)=(2,5),(10,41),(410,821)$ if $t=1$. Use $(4,17)$ for $t=2$, $(8,257)$ for $t=3$, and $(32,641)$ for $t=5$. In each pair $q$ divides $2^d+1$ exactly once, so each cited prime is forced into the remaining odd multiplier. An exponent of exact binary valuation $t$ divisible by a required $d=2^t u$ is an odd multiple of $d$, of density $1/(2d)$. Allow every exponent at $t=4$ and $t\ge6$. Summing the six contributions gives
$$
 \frac{1}{4\cdot5\cdot41\cdot821}+\frac1{8\cdot17}+\frac1{16\cdot257}
 +\frac1{32}+\frac1{64\cdot641}+\frac1{64}<\frac{109}{2000}.
$$
The auxiliary divisibility step, the six finite valuation checks, and the final rational comparison are checked by Lean. [Valuation identity](residual_exponent_factors.lean) [Divisor and arithmetic certificates](squarefree_quotient.lean)

## Exact classification when $J$ is empty

For even $a$, $B\equiv2\pmod3$. With $J$ empty the seed components multiply to $B$, so at least one is $2\bmod3$. The even-exponent result excludes $a\ge10$, and the odd-exponent result excludes odd $a\ge5$. For completeness the seed forests at $1\le a\le9$ give the following direct checks. Every prime in $Q$ occurs once and is absent from $B$.

| $a$ | Seed components | Forced result |
|---|---|---|
| 1 | 3 | $Q=1$ |
| 2 | 5 | $Q=3$ |
| 3 | 9 | $9+1$ forces 5, whose successor forces the seed prime 3 |
| 4 | 17 | $9\mid18$ |
| 5 | 3, 11 | $3\mid12$ reaches a seed |
| 6 | 5, 13 | $Q=3\cdot7$ |
| 7 | 3, 43 | $43\to11\to3$ reaches a seed |
| 8 | 257 | $257\to3$ and $257\to43\to11\to3$ both consume 3 |
| 9 | 27, 19 | $19\to5\to3$ reaches a seed |

Every residual prime is reached from a seed, since its unique supplier has larger component value, so these lists are exhaustive. Independently, two distinct unitary perfect numbers must disagree at a prime dividing both: a successor leaving the intersection of their supports would divide both doubled numbers if the common exponents agreed. The Lean theorem `eq_of_common_exponents` proves this directly. In the present class, $a$ fixes every exponent at every prime that occurs, so it determines at most one solution. The three surviving factorizations satisfy the unitary divisor equation directly. For the full conjecture the remaining numbers have at least one raised odd exponent. Neither the reciprocal estimate nor the parity condition on a raised seed gives a uniform bound on $a$.

## Exact classification when $C=3$

Now $J=\{3\}$ and every other base takes its default exponent $\max(1,v_p(B))$. The component at 3 has exponent at least two, so the Mersenne leaf 3 is absent.

For odd $a$, the exponent at 3 is $1+v_3(B)$ and $v_3(Q)=1$. At most one leaf is created by removing edges to 3, and its successor has odd part exactly 3. Its entire path costs at most $4/3$. Indeed a starting component at least 11 has $C(r)\le12/10$ in the path-bound notation. The only smaller possibility is 5. A next component there is either 9, which ends the path because its base is 3, or at least 19 since it is one below an even multiple of 5. In the first case the product is $(6/5)(10/9)=4/3$; in the second it is at most $(6/5)(20/18)=4/3$. When $a\ge5$, multiplying by the paths from 7, 31, 127 and larger leaves gives at most $(33/32)(4/3)(4/3)(16/15)(64/63)L<2$.

For even $a$, the component at 3 is 9 and $v_3(Q)=2$. Its successor 10 forces $5\mid Q$. The prime 5 takes its default exponent, so $5\nmid B$ and it occurs simply. Hence $4\mid a$. After removing edges to 3, the leaf 5 has 9 as its unique parent and accounts for a factor $4/3$. The successor of 5 consumes one of the two occurrences of 3. Some seed component $x$ is $2\bmod3$ because their product is $B\equiv2\pmod3$, and this component consumes the second occurrence. Its seed base is $1\bmod8$ because the order of 2 modulo that prime divides $2a$ and does not divide $a$. Thus $v_2(x+1)=1$. If $x$ were also a leaf created by deleting edges to 3, we would have $x+1=2\cdot3$, contrary to $5\nmid B$. All remaining leaves are Mersenne, so the same path bound excludes $a\ge8$.

Only $a=1,3,4$ remain. At $a=1$ the components 9 and 5 close and give 90. At $a=3$ the odd components forced from the seed are 27 and 7; their successors provide no occurrence of 3, whereas $v_3(Q)=1$. At $a=4$ the seed 17 supplies two occurrences of 3 and the forced 5 supplies a third, exceeding $v_3(Q)=2$. For the first two checks the reached set is exhaustive: it is closed under all successor prime factors, and the support-cut theorem forces any nonempty closed subset containing 2 to be the full support.

## An independent bounded search over the excess product

The executable fixes the binary exponent and starts with the prime factors demanded by $B$. Each demanded prime $p$ with unknown full exponent $e$ must receive at least the larger of its current demand and its default exponent. Try that exponent and each successive one while the product charged to $C$ stays within the specified bound. Factor $p^e+1$ and add its odd valuations to the demands. Reject a branch as soon as demand exceeds an already assigned exponent or the remaining binary valuation cannot pay at least one per pending odd prime. When all demands are processed, the support-cut theorem excludes any undiscovered component. Check every exact exponent and all binary valuations and verify the unitary divisor identity directly at each hit.

For $1\le a\le195$ and $C\le2^{32}$, the search visited 2,830,267 states and recovered precisely the five known numbers. In their usual order their excess products are $1,1,3,1,125$. This search imposes no bound on $n$ or on its number of odd components beyond what the two input bounds imply. The seed factorizations are verified against the existing prime certificates, and new row factorizations use independently checked prime witnesses. Reproduce with ordinary Python 3, assertions enabled, and GNU `factor`, using `python3 research/Erdos1052/excess_product.py 195 4294967296`. [Exact search](excess_product.py)
