# A bound outside arbitrarily many chains rooted at Mersenne primes

Let $n=2^a m$ be unitary perfect, with $m$ odd. Select any disjoint chains of simple odd prime components with $p_{i+1}+1=2^{k_i}p_i$, each starting at a Mersenne prime. Let $E$ be the odd prime-power components outside the selection. Then

$$
(1+2^{-a})\prod_{Q\in E}(1+1/Q)>1+2^{-30}.
$$

In particular, if $a\ge32$ then $\sum_{Q\in E}1/Q>\log(1+2^{-32})$. The number of selected chains and their lengths can both be arbitrarily large.

## Bounding all large roots

A chain starting at $r$ has product at most $(r+1)/(r-1)$ by [telescoping](one_chain.md). For $r=2^k-1$ this is $1/(1-2^{1-k})$. Distinct chains have distinct roots. The product of all selected chain factors with $k\ge37$ is therefore at most

$$
\left(1-\sum_{k\ge37}2^{1-k}\right)^{-1}=(1-2^{-35})^{-1}.
$$

Here the inequality follows by multiplying $(1-u)(1-v)\ge1-u-v$ over the nonnegative terms. For $k<37$ prime roots require prime $k$. The candidates $2^{11}-1,2^{23}-1,2^{29}-1$ have proper factors $23,47,233$, respectively. Hence only the exponents $2,3,5,7,13,17,19,31$ need be considered below 37.

## Finite computation

Suppose the product of the binary factor and the factors outside the selected chains were at most $C=1+2^{-30}$. Choose the subset $S$ of the eight small roots that actually occur. The empty subset is impossible since $C/(1-2^{-35})<2$. For each of the other 255 subsets, write $x_r$ for the normalized terminal prime of its chain and put $D=\prod_{r\in S}(r+1)/2$, where the division by 2 occurs once, after multiplication. Telescoping gives

$$
 D\le\prod_{r\in S}x_r\le D C/(1-2^{-35}).
$$

[The exact search](mersenne_chain_search.py) subdivides a box in just one coordinate at each step. An upper ceiling $u$ in that coordinate becomes $2u$ or $2u-1$. The product denominator doubles. The product of the lower bounds uses $u-1$ in that coordinate. Discard boxes whose entire closed product interval misses the required interval. The [finite prefix lemma](one_chain.lean) requires every odd ceiling to be a prime in the chain. A repeated odd ceiling, a proper odd divisor below 500, or a failed Fermat congruence to base 2 or 3 therefore suffices to discard a child. Passing a primality filter retains the box for further checks.

The search visits 9,214 boxes. The deepest box needing subdivision is at depth 142. Every box is excluded, proving the bound. For the reciprocal consequence use $(1+2^{-32})^2<1+2^{-30}$ and $\log(1+1/Q)\le1/Q$.

## Lean replay of the product gap

The [Lean theorem](mersenne_gap.lean) accumulates the factor $1+1/p$ at each prime of an arbitrary finite chain. It proves the large-root product bound by induction and covers all subsets of the eight small roots by checked interval subdivision. The [checker](dyadic_boxes.lean) verifies a proper divisor whenever an odd ceiling is discarded. The generated proof also gives the bound on the uncovered odd product at $a\ge32$, in arbitrary chain order. Both theorems use the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Generate a standalone source file with `python3 mersenne_gap_certificate.py > MersenneGap.lean`. In the pinned Mathlib environment, run `lake env lean MersenneGap.lean`. The generator uses GNU factor to find divisor witnesses, which Lean checks by integer arithmetic. [Certificate generator](mersenne_gap_certificate.py)

## Consequence for the odd parts of shifted primes

In a unitary perfect number, make an edge $q\to p$ between simple odd prime components when the odd part of $p+1$ equals the prime $q$. A vertex has at most one incoming edge by definition. It has at most one outgoing edge because two such successors would give $q^2\mid\sigma^*(n)=2n$ while $q$ occurs to exponent one. The edges strictly increase, so all simple odd components are partitioned into chains.

Let $B$ consist of the roots in this partition that are not Mersenne primes. For each $p\in B$, the odd part of $p+1$ is either composite or a prime occurring to exponent at least two in $n$. Indeed, that odd part divides $2n$, and a simple prime would supply an incoming edge. Apply the preceding bound to all chains rooted at Mersenne primes. Bound each remaining chain product by $(p+1)/(p-1)$ and take logarithms. This gives the following inequality for every unitary perfect number:

$$
\log(1+2^{-30})
<
2^{-a}+\sum_{q^e\parallel m,\ e\ge2}q^{-e}
 +\sum_{p\in B}\frac{2}{p-1},
$$

where $q$ ranges over primes. Thus large binary exponent forces a positive combined contribution from repeated odd components and from simple primes whose shifted odd parts have the stated factorization. The product gap used here has a complete Lean proof. The graph decomposition and logarithmic consequence are written arguments. The inequality leaves open whether all possible supports satisfy a uniform upper bound on $a$.

## Classification with one exceptional odd component

The only unitary perfect numbers whose odd components are covered by **any number** of disjoint Mersenne-rooted chains and at most one other odd prime-power component are **6, 60 and 87360**.

For squarefree odd part the list follows from [Graham's theorem](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf). The chains $3$, then $3,5$, then $3,5$ together with $7,13$ realize the three examples. Suppose henceforth that the exception is a proper odd prime power $Q=q^e$ with $e\ge2$. There can be no other repeated odd component.

**Large exponents.** For $a\ge65$, the gap above implies $Q<2^{31}$, since $(1+2^{-65})(1+2^{-31})<1+2^{-30}$. Use the same eight small roots. The exponents $37,41,43,47,53,59$ also give composite Mersenne numbers, as witnessed in each case by a failed Fermat congruence. Hence the tail of all remaining possible root chains is bounded by $(1-2^{-59})^{-1}$. With no small root even $(10/9)(1+2^{-65})/(1-2^{-59})<2$.

For each nonempty subset of small roots, [the exhaustive check](mersenne_one_exception.py) enumerates all proper odd prime powers below $2^{31}$ whose base is outside the subset. For a block of these powers from $Q_0$ through $Q_1$, it excludes the closed interval

$$
\left[D(1+1/Q_1),\ D(1+1/Q_0)(1+2^{-65})/(1-2^{-59})\right]
$$

by joint endpoint subdivision. Any unresolved block is divided in half. This covers 6,547 intervals across the 255 root subsets and leaves no unresolved singleton. Thus $a\le64$.

**Small exponents.** If $t_i$ is the terminal prime of the chain from $r_i$, taking odd parts after telescoping the exact equality gives

$$
(2^a+1)\operatorname{odd}(Q+1)=Q\prod_i t_i,
$$

where $\operatorname{odd}(z)$ removes all powers of 2 from $z$. In particular $Q\mid 2^a+1$ by coprimality. For $1\le a\le64$ there are only 21 candidate pairs $(a,Q)$. The integer $(2^a+1)\operatorname{odd}(Q+1)/Q$ must be squarefree and determines all the terminal primes. Starting at a terminal prime $p$, the predecessor must be $\operatorname{odd}(p+1)$ until it equals 1 at a root. Reject any composite predecessor, reused prime, or occurrence of $q$, then check the exact unitary abundancy equality. The [replay](mersenne_one_exception.py) excludes all 21 pairs. It verifies every proposed factorization by multiplication and every prime factor recursively by a multiplicative order certificate.

Consequently **every unitary perfect number with exactly one repeated odd prime base $q$ has a simple odd component $p$ for which the odd part of $p+1$ is composite or equals $q$**. In the absence of such a component, the canonical chains constructed above all start at Mersenne primes, and the classification gives only squarefree odd parts. The classification uses the written reduction and exact arithmetic replay.


## Two bounded repeated components when all simple components lie on these chains

The high-exponent calculation above gives a further bound even when other components remain. Select any disjoint Mersenne-rooted chains and any one proper odd prime-power component $Q_0$ outside them. If $R$ is the binary factor times the product of every other uncovered odd factor, then $R>1+2^{-65}$. Indeed, if $R$ were smaller or equal, the first product gap would force $Q_0<2^{31}$. The same 6,547 intervals would then exclude the configuration, since they use only $1\le R\le1+2^{-65}$. Thus, at $a\ge67$, the remaining odd factors alone have product greater than $1+2^{-67}$.

Suppose now that **all** simple odd components lie on disjoint Mersenne-rooted chains and $a\ge67$. There must be at least two proper odd prime-power components. The smallest has value at most $2^{68}$ and the second-smallest has value at most $2^{138}$. To see this, if a collection of distinct-base proper powers all exceed $K^2$, the bases at most $K$ contribute at most $K/K^2$ to the reciprocal sum. The larger bases contribute at most $\sum_{j>K}j^{-2}\le1/K$ by telescoping $1/(j(j-1))$. Hence the total is at most $2/K$. The first product gap gives a reciprocal sum greater than $\log(1+2^{-32})>2^{-33}$, contradicting this bound with $K=2^{34}$. After setting aside the smallest power, use $\log(1+2^{-67})>2^{-68}$ and $K=2^{69}$. The bound on the second component uses the Python-checked one-exception interval calculation.
