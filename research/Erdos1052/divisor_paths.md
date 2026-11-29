# Repeated odd prime bases in a unitary perfect number

Write $n=2^a\prod_{p\in S}p\prod_{q\in R}q^{e_q}$, where $S$ consists of the simple odd prime divisors and $e_q\ge2$ for $q\in R$. Assume $\sigma^*(n)=2n$. Then

$$
a\ge38\quad\Longrightarrow\quad H:=\sum_{q\in R}\frac1q>2^{-39}.
$$

In particular, if there are $h$ repeated odd prime bases, one of them is less than $2^{39}h$ whenever $a\ge38$. This applies regardless of their exponents or the number of simple primes. The reciprocal in $H$ uses the prime base. A fixed base can still have arbitrarily large exponent.

## Divisibility paths and removal of the repeated bases

Draw an edge $t\to p$ between elements of $S$ whenever $t\mid p+1$. Each edge has $p\ge2t-1>t$. A vertex $t$ has at most one successor, since two occurrences of $t$ on the divisor-sum side would imply $t^2\mid 2n$. The same observation makes the simple-prime part of each $p+1$ squarefree. This is the increasing-prime path argument used by Graham for squarefree odd parts. [Graham, *Unitary perfect numbers with squarefree odd part*](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)

Along the successive descendants of a vertex $r$, the primes satisfy $p_i\ge1+2^i(r-1)$. Consequently the product of their factors $1+1/p_i$, including $r$, is at most $(r+1)/(r-1)$. The comparison product telescopes since $1+2^{i+1}(r-1)+1=2(1+2^i(r-1))$.

Mark a vertex $p$ directly if some repeated prime $q\in R$ divides $p+1$. Mark all its descendants as well. Write $p+1=2^k u v$ with $k\ge1$, $u>1$ supported on $R$, and $v$ a product of distinct elements of $S$. All odd prime divisors of $p+1$ divide $n$. Put $Z=\prod_{q\in R}(1-1/q)^{-1}$. Unique factorization and positivity give

$$
\sum_{p\ \mathrm{directly\ marked}}\frac{1}{p+1}
\le \left(\sum_{k\ge1}2^{-k}\right)(Z-1)\prod_{t\in S}(1+1/t)
\le 2(Z-1).
$$

The last inequality uses the full unitary abundancy product $2$. If $H<1/5$, then $Z\le1/(1-H)$ by $\prod(1-z_i)\ge1-\sum z_i$ for $0\le z_i\le1$. The marked simple primes are covered by the descendant paths of the directly marked vertices. Counting overlaps increases the upper bound. Including all repeated components, the total product removed is at most

$$
Z\prod_{p\ \mathrm{directly\ marked}}(1-2/(p+1))^{-1}
\le \frac{1}{1-H}\frac{1}{1-4H/(1-H)}
=\frac1{1-5H}.
$$

The remaining vertices have a stronger property. The odd part of each $p+1$ is exactly the product of a subset of earlier remaining vertices, and every vertex is used at most once as a parent. Indeed, any marked parent would have marked its successor. Vertices with no parents are Mersenne primes. Several parents may share a successor.

Remove in turn all Mersenne roots $r=2^k-1$ with $k\ge61$, together with their descendants. Their product is at most $(1-2^{-59})^{-1}$, using the same path bound and $\sum_{k\ge61}2^{1-k}=2^{-59}$. Every remaining root is among $3,7,31,127,8191,131071,524287,2147483647$. A Mersenne prime needs prime exponent, and for the other prime exponents below 61 the checker exhibits a failed Fermat congruence.

## A gap for the remaining forest

Let $A$ be the product of the factors of a forest on any subset of these eight roots, with simple-prime parents used at most once as above. The exact finite calculation gives

$$
A\le2\quad\Longrightarrow\quad A<2/(1+2^{-36}).
$$

Start with the chosen roots as available terminals. Process all other primes in increasing order. At a cutoff $b$, each next prime must have form $2^k\prod_{t\in J}t-1>b$ for a nonempty subset $J$ of the available terminals. For every $J$, compute the least such integer and take the smallest of those candidates. One branch skips it. The other branch, when the candidate passes the primality filters, consumes its parents, adds it as a new terminal and multiplies $A$ by its abundancy factor. Unique factorization makes the parent subset unique on every genuine prime forest. Fixed roots can be included at the outset since no other vertex can be a parent of a Mersenne prime.

For a current terminal $t$, its first future successor $s$, if present, satisfies $s-1\ge\max(b,2(t-1))$. Every future vertex descends from some current terminal. The product still available is therefore at most

$$
\prod_t\left(1+\frac{2}{\max(b,2(t-1))}\right).
$$

This upper bound permits paths to merge. Stop a branch when its current product exceeds 2 or its maximum possible product lies below the proposed interval.

[The exact search](forest_gap_search.py) visits 14,490 states for the 255 nonempty root subsets. The empty subset gives 1. A separate breadth-first replay used exact certified factorizations for the primality decisions and repeated doubling to generate the next candidate. It visited 14,491 states including the empty subset. The greatest cutoff it visited was 957,660,786,687. The forest exhaustion and graph reduction have arithmetic and written proofs. Lean verifies the [path bound and final scalar inequality](divisor_paths.lean) as well as the separate [pure-chain gap](mersenne_chains.md).

Finally, if $a\ge38$ and $H\le2^{-39}$, all the factors outside the retained forest together contribute at most

$$
\frac{1+2^{-38}}{(1-5\cdot2^{-39})(1-2^{-59})}<1+2^{-36}.
$$

The forest gap then makes the total product strictly less than 2, proving the stated bound on $H$.

## How much binary valuation can come from primes below a cutoff

Let $X\ge2$ be an integer, $L=\lfloor\log_2(X+1)\rfloor$, and let $h_X$ and $E_X$ be the number of repeated odd bases $q\le X$ and the sum of their exponents. Write $e_p=1$ for simple primes and let $\pi(L)$ count primes up to $L$. Then

$$
W(X):=\sum_{p\mid n,\ 2<p\le X}v_2(p^{e_p}+1)
\le (L+1)\left[h_X+\min\{(L+1)^{h_X+1},\ \pi(L)+E_X\}\right].
$$

In the original graph, choose one incoming edge whenever there is a simple odd parent. With at most one outgoing edge, the resulting directed paths are disjoint. Every path source $r\le X$ has $r+1=2^k\prod_{q\in R,\ q\le X}q^{b_q}$. Each exponent is at most $L$, so there are at most $(L+1)^{h_X+1}$ possibilities. Alternatively the Mersenne sources have prime exponents up to $L$. Each other source consumes one occurrence of a repeated prime, and at most $E_X$ such occurrences are available from $2n$.

If $p$ follows $t$ along a path and $k=v_2(p+1)$ then $p-1\ge 2^k(t-1)$. Thus the sum of binary valuations along the path prefix up to $p\le X$, including its source $r$, satisfies

$$
2^{\sum k}\le (r+1)(p-1)/(r-1)\le2(p-1).
$$

It contributes at most $L+1$ to $W(X)$. A repeated prime $q\le X$ contributes at most $L$: for an even exponent $v_2(q^{e_q}+1)=1$, and for an odd exponent it equals $v_2(q+1)$. This proves the inequality. The [Lean path lemma](divisor_paths.lean) verifies the binary bound through an arbitrary finite path. Both smallest-parent and largest-parent choices were tested on all five known examples.

The same argument gives a uniform bound for the reciprocal sum of large components if $h=|R|$ is fixed. Put $M(Y)=(1+\log_2(Y+1))^{h+1}$. There are at most $M(X)$ sources up to $X$. On each such disjoint path, the first vertex $t>X$, if present, starts a tail of reciprocal sum at most $2/(t-1)\le2/X$. For larger sources $r$ group them in $(2^jX,2^{j+1}X]$. Their total path reciprocal sum is at most $\sum_{j\ge0}2 M(2^{j+1}X)/(2^jX)\ll_h M(X)/X$. The large repeated components add at most $h/X$ when ordered by their entire prime-power values. Thus $\sum_{p^{e_p}>X} p^{-e_p}\ll_h (1+\log X)^{h+1}/X$ uniformly in the repeated bases and exponents.

For fixed $h=|R|$ this gives $W(X)\ll_h (1+\log X)^{h+2}$. Since $W(P)=a+1$ at the largest odd prime divisor $P$, it follows that $\log P\gg_h a^{1/(h+2)}$ for large $a$. More precisely, at least half the binary valuation comes from primes above $\exp(c_h a^{1/(h+2)})$ for a sufficiently small constant $c_h>0$. Along any family with $P\le a^C$ for a fixed $C$, the same inequality forces $|R|\ge(1-o(1))\log a/\log\log a$ and $\sum_{q\in R} e_q\gg_C a/\log a$. These bounds allow configurations with one fixed small repeated base and very large simple primes.

## The odd binary exponent branch with $3^7$ as its only repeated odd component

For this branch, $W(2^{24})\le256$. In particular, at odd $a\ge257$ some simple prime exceeds $2^{24}$, and at least $a-255$ binary valuation units come from simple primes above that cutoff.

Indeed, $3^7+1=4\cdot547$, $547+1=4\cdot137$, and $137+1=2\cdot3\cdot23$ force the simple components $547,137,23$. The vertex 137 has the simple parent 23, so it consumes a factor of 3 outside the sources. The binary component also consumes a factor of 3 since $a$ is odd. There are at most five remaining occurrences of 3 to supply all non-Mersenne sources. This bound uses the exact multiplicity of 3 in $2n$.

There are at most six possible Mersenne sources up to $2^{24}$, namely $7,31,127,8191,131071,524287$. The prime 3 is repeated, and exponents 11 and 23 give composites divisible by 23 and 47 respectively. For a Mersenne source $r\ge7$ the path weight up to $p\le2^{24}$ satisfies $2^{\sum k}\le (r+1)(p-1)/(r-1) < 2^{25}$ and contributes at most 24. For a non-Mersenne source $r=2^k3^j-1$, $j\ge1$, we have $2^k/(r-1)=1/(3^j-2^{1-k})\le1/2$. The path weight is therefore at most 22, since $2^{\sum k}\le(p-1)/2<2^{23}$. Adding $v_2(3^7+1)=2$ gives $6\cdot24+5\cdot22+2=256$.
