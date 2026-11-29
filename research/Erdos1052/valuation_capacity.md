# Large valuations forced by the simple prime factors of a unitary perfect number

Let $n$ be unitary perfect, put $a=v_2(n)$, and write $e_q=v_q(n)$, with $e_q=0$ at absent primes. Fix $B\ge1$. Define
$$
 F_B(q)=\exp((\log q)^B),\qquad
 H_B(n)=\sum_{q\text{ odd prime},\ e_q>F_B(q)}\frac1q .
$$
All logarithms are natural. Uniformly in $n$ and $X\ge3$,
$$
 \sum_{p\ge X,\ e_p=1,\ p\text{ odd prime}}\frac1p
 \ll_B \frac{\exp(H_B(n))}{(\log X)^{1/B}}.                         \tag{1}
$$
If $Q_j$ is the $j$th smallest exact odd prime power $p^{e_p}\parallel n$, ordered by value, then
$$
 \log Q_j\ll_{j,B}\exp(B H_B(n)).                                      \tag{2}
$$
Consequently, if for each odd prime $q$ one has $e_q\le q^K$ with fixed $K$, apart from exceptions of bounded reciprocal sum, every fixed rank $Q_j$ is uniformly bounded when it exists. Take $B=2$, since $q^K\le F_2(q)$ for $q\ge e^K$. A finite number of exceptional small bases can have arbitrary valuations. The full finiteness conjecture still requires control over solutions containing fixed small components.

## Counting sources with finite valuation allowances

For any finite set $T$ of odd primes, the number of distinct source primes $p\mid n$ for which some $q\in T$ divides $p^{e_p}+1$ is at most $\sum_{q\in T} e_q$. Each hit spends at least one unit of valuation in $\prod_{p\mid n}(p^{e_p}+1)=2n$. For odd $e_p$ this includes every source with $q\mid p+1$. The same allowance applies across a whole interval of modulus primes, including those dividing $n$. Lean verifies this counting step and the inequality obtained by adjoining any finite set of surviving residue classes. [Lean proof](valuation_sieve.lean)

Write $N(t)$ for the number of odd prime divisors $p\le t$ having odd exponent. Set $Q=\lfloor\sqrt t\rfloor$, $z_0=Q^{1/16}$, and
$$
 y=y_B(t)=\exp((\log t/64)^{1/B}).
$$
For large $t$, $y\le z_0$ and $y F_B(y)\le t^{1/32}$. Remove from the sources all those for which $p+1$ is divisible by an odd prime $q\le y$ with $e_q\le F_B(q)$. The counting step bounds the number removed by $y F_B(y)$. Discard also $p\le\sqrt t$. The remaining sources avoid zero at every odd prime modulus through $z_0$ and also avoid $-1$ at each of the selected primes through $y$.

Montgomery's large sieve now gives
$$
 N(t)\ll_B \sqrt t+t^{1/32}+
 \frac{t\exp(H_B(n))}{\log t\log y}.
$$
Indeed the unrestricted sieve product through $z_0$ with the zero class contributes $\gg\log t$. Using $-1$ at all odd primes through $y$ gives another factor $\gg\log y$. The omitted extra exclusions cost at most $H_B(n)+O(1)$ in the logarithm, since $\log((q-1)/(q-2))=1/q+O(q^{-2})$. For squarefree denominator weights supported on primes through $z_0$, the expected $\log d$ is at most $4\log z_0$ when normalized to total weight one. At least half the weight remains at $d\le Q$. Partial summation proves (1), in fact for all odd-exponent sources. [Montgomery's inequality, Theorem 1](https://ecroot.math.gatech.edu/gallagher.pdf), [sieve denominator calculation](small_odd_prime_factors.md#sieve-for-the-primes-occurring-to-the-first-power)

To obtain (2), remove the first $j-1$ odd components. For all sufficiently large $a$, the rest contribute at least a constant $\delta_j>0$ to the logarithm of the odd abundancy. This follows from the compact gap for products of $j-1$ odd-component factors. For $T=Q_j$, the remaining components with base at most $\sqrt T$ contribute at most $1/\sqrt T$. The repeated bases above $\sqrt T$ cost $O(1/\sqrt T)$ by the sum of reciprocal squares. The simple bases above $\sqrt T$ obey (1). This gives (2); bounded binary exponents account for finitely many solutions by Subbarao and Warren. [Compact gap](small_odd_prime_factors.md#a-gap-in-the-contribution-from-a-bounded-number-of-odd-components), [Subbarao and Warren, Theorem 3](https://doi.org/10.4153/CMB-1966-018-4)

## A larger threshold giving a bounded prime power at every fixed rank

Fix $0<\alpha<1$, take $F(q)=\exp(\exp((\log q)^\alpha))$, and let $H_F$ count the reciprocal mass of odd primes with $e_q>F(q)$. Then for large $X$
$$
 \sum_{p\ge X,\ e_p\text{ odd}}\frac1p
 \ll_\alpha \frac{e^{H_F}}{(\log\log X)^{1/\alpha-1}} .
$$
In particular bounded $H_F$ again bounds each fixed $Q_j$. To see this take $\log y=(\log((\log t)/64))^{1/\alpha}$ for sufficiently large $t$. Then $F(y)=t^{1/64}$ and $y=t^{o(1)}$. The same counting proof gives $N(t)\ll_\alpha e^{H_F}t/(\log t\,(\log\log t)^{1/\alpha})$. Partial summation uses the convergent integral of $u^{-1/\alpha}$ for $u\ge\log\log X$. The compact-gap proof of (2) applies with this tail bound.

## A common interval where the exponents exceed the prescribed function

Consider a family of unitary perfect numbers with a cutoff $L\to\infty$. Assume that the odd prime divisors below $L$ have reciprocal sum bounded by a fixed $K$, and that the simple prime divisors at least $L$ have reciprocal sum at least a fixed $\eta>0$. These hypotheses hold when $L$ is the $j$th smallest odd prime divisor for fixed $j$. They also hold for the least prime divisor above 3 that repeats or is 2 modulo 3, and for the other cutoffs listed in the progression theorem. [Ordinary prime cutoffs](small_odd_prime_factors.md), [exceptional prime cutoffs and the common-interval argument suggested by Neon](exceptional_progressions.md)

For each fixed $B\ge1$ there is $z\le C_\eta(a+1)$ such that
$$
 w=\log(\log z/\log L)\gg_{B,K,\eta}\log L.
$$
For every fixed $D\ge1$ and every fixed reduced residue class $b\bmod m$, the same interval satisfies
$$
 \sum_{\substack{L\le q\le z,\ q\equiv b\bmod m,\ q\text{ prime}\\
                  e_q>F_B(q),\ 2^D\mid e_q}}\frac1q
 = \left(\frac1{\varphi(m)}+o_{B,D,m,K,\eta}(1)\right)w.              \tag{3}
$$
In particular each such residue class supplies reciprocal mass $\gg_{B,D,m,K,\eta}\log L$ from primes with these two simultaneous exponent conditions.

Here are the details of the interval selection. Set $t=L^{\exp s}$ and let $g(s)$ be the sum of $1/q$ over primes $L\le q\le y_B(t)$ with $e_q\le F_B(q)$, interpreted as zero for an empty interval. Sieve simple sources using the extra residue $-1$ at absent odd primes below $\min(L,z_0)$ and at the primes counted by $g(s)$. Take the prefix with $q<L$ to avoid an overlap at the endpoint. The first set supplies a product factor $\gg_K\log L$, since $z_0\gg t^{1/33}$, $t\ge L$ and the prefix support costs $O(K+1)$ in its logarithm. The second supplies $\gg\exp(g(s))$ after deleting at most $t^{1/32}$ sources. Mertens' bound gives $\exp(g(s))\ll\max(1,\log t/\log L)$, so the discarded sources and primes through $\sqrt t$ fit in the resulting estimate
$$
 N_1(t)\ll_K\frac{t e^{-g(s)}}{\log t\log L},
$$
where $N_1(t)$ counts simple primes in $[L,t]$. Since at most $a+1$ odd primes divide $n$, at least $\eta/2$ of the simple reciprocal sum lies at or below $T=2(a+1)/\eta$. Partial summation, including the endpoint contribution $N_1(T)/T=O_K(1/\log^2 L)$, yields
$$
 \int_0^{\log(\log T/\log L)}e^{-g(s)}\,ds\ge c\log L .
$$
Take $h=c\log L/3$. Some $s\ge h$ in the integration range has $g(s)\le2\log(s/h)$, since otherwise the integral is at most $h+\int_h^\infty (h/s)^2ds=2h$. Choose $z=y_B(t)$. Then
$$
 w=s/B-(1-1/B)\log\log L-(\log64)/B,
$$
so $w\gg_B s$ for large $L$ and $g(s)=o(w)$. All the primes in the interval with exponent at or below the threshold together have reciprocal sum $o(w)$.

For each fixed $d<D$ the sources having $v_2(e_p)=d$ satisfy $p^{2^d}+1\mid2n$. Sieve them at the absent primes below $L$ that are 1 modulo $2^{d+1}$, where there are $2^d$ additional roots to exclude. Their reciprocal sum on $[L,z]$ is $O_{d,K}((1+w)/\log L)$, by the prefix sieve in the common-interval proof. Mertens' theorem gives $w/\varphi(m)+O_m(1)$ for the mass of all primes of the prescribed class. Removing both exceptional sets proves (3). [Prefix sieve](exceptional_progressions.md#a-common-interval-fills-up-in-every-reduced-residue-class), [Williams, Mertens' theorem in progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

The counting lemmas have a Lean kernel check. Equations (1)–(3) are written analytic deductions.
