# An odd prime divisor congruent to 3 modulo 4 in a unitary perfect number

Working proof for Erdős #1052, 29 November 2026. The companion program verifies the finite inequalities with integers and rational numbers. Run it with Python 3. [Arithmetic certificate](pure_support_certificate.py) The argument uses the published arithmetic large sieve. It applies to arbitrary odd prime powers. The full finiteness question remains open. Neon suggested examining the case in which every odd prime divisor is 1 modulo 4.

Write a unitary perfect number as $n=2^a\prod p^{e_p}$, with $p$ odd. Evenness and the product formula are classical. Suppose all such primes are 1 modulo 4. The product formula gives
$$
 (2^a+1)\prod_p(p^{e_p}+1)=2n,\qquad
 \prod_p(1+p^{-e_p})=2^{a+1}/(2^a+1).
$$
Every odd prime factor of any successor $p^{e_p}+1$ divides $n$. For odd $e_p$, $p+1\mid p^{e_p}+1$. If $p=5\pmod8$, the odd number $(p+1)/2$ is 3 modulo 4 and has a prime factor 3 modulo 4. Thus all primes with odd exponent belong to
$$
 A=\{p\text{ prime}:p=1\pmod8,\quad q\nmid p+1\ \text{for every prime }q=3\pmod4\}.
$$
For $M=2^{23}$, the integer sieve in the accompanying program gives
$$
 \sum_{p\le M,\ p\in A}1/p+
 \sum_{p\le M,\ p=1\ (4),\ p\notin A}1/p^2
 \le 144133775322/10^{12}.
$$
The terms above $M$ of the square-reciprocal sum are at most $1/M$. We bound the remaining sum over $A$.

## Counting the sifted primes

Put $A_M(x)=\#\{p\in A:M<p\le x\}$. Take $Q=\sqrt{x}/16$. On writing $p=8k+1$, each odd prime $l\le Q$ forbids the class $p=0\pmod l$ for primes $p>Q$. For $l=3\pmod4$ it also forbids $p=-1\pmod l$. These are distinct classes in $k$. Write $\nu_l=1$ or $2$ accordingly. The arithmetic large sieve gives
$$
 A_M(x)\le Q+(x/8+1+Q^2)/G(Q),\qquad
 G(y)=\sum_{d\le y,\ d\text{ odd squarefree}}\prod_{l\mid d}\frac{\nu_l}{l-\nu_l}.
$$
The variable $k$ lies in an interval of length at most $x/8+1$. Primes up to $Q$ were accounted for separately. The standard numerator is $N+Q^2-1$ for an interval of $N$ integers. [E. Croot and C. Elsholtz, *On variants of the larger sieve*, statement of Montgomery's large sieve](https://ecroot.math.gatech.edu/gallagher.pdf)

## A lower bound for the sieve denominator

Let $B(x)=\sum_{r\le x}1/r$ over integers supported on primes 3 modulo 4, including 1. Write $F(x)=\sum_{ab\le x}1/(ab)$ over two such integers. Let $H(x)$ be the odd harmonic sum up to $x$, zero for $x<1$. Integration of $1/(2t+1)$, retaining the first term separately, gives $H(x)\ge\frac12\log x+0.45$ for $x\ge1$, since $1-\frac12\log3>0.45$. The weaker $H(x)\ge\frac12\log x$ holds for all positive $x$.

Let $\chi$ be the nonprincipal character modulo 4. Its harmonic partial sums are at most 1 and at most $13/15$ once the upper endpoint is at least 3, by the alternating series. The convolution of the indicator of the preceding semigroup with itself and with $\chi$ counts odd integers with an extra choice of a square supported on that semigroup dividing the integer. At each prime 3 modulo 4 the formal power series identity is $(1-T)^{-2}(1+T)^{-1}=(1-T)^{-1}(1-T^2)^{-1}$. Therefore
$$
 F(x)\ge (2/15)F(x/3)+\sum_r H(x/r^2)/r^2.
$$
Iterate four times, using only $r\in\{1,3,7,9,11,19,21,23\}$, and drop the nonnegative remainder. Put $w=(2/15)^j/r^2$, $c=j\log3+2\log r$, for $0\le j<4$. For $x\ge1$, keep the extra 0.45 from the term $(j,r)=(0,1)$. This gives
$$
 B(x)^2\ge F(x)\ge (\tfrac12\sum w)\log x+0.45-\tfrac12\sum wc\ge \tfrac23\log x.
$$
The certificate bounds the coefficient below by 0.6684 and the constant term below by 0.0729.

For odd $m$, set $W(m)=2^{\Omega_3(m)}$, where the subscript counts prime factors 3 modulo 4 with multiplicity. Grouping by the radical shows $G(y)\ge\sum_{m\le y,\ m\text{ odd}}W(m)/m$, since for a fixed prime the full geometric sum over positive powers is $\nu_l/(l-\nu_l)$. The coefficients of $W$ are the convolution of the odd-integer indicator, the semigroup indicator, and a nonnegative correction. At each prime 3 modulo 4 the correction is $(1-T)^2/(1-2T)=1+\sum_{i\ge2}2^{i-2}T^i$. The first two factors alone give a harmonic sum at $y\ge1$ of at least
$$
 \sum_r H(y/r)/r\ \ge\ \tfrac12\int_1^y B(t)\,dt/t
 \ \ge\ \tfrac13\sqrt{2/3}\, (\log y)^{3/2},
$$
where the sum is restricted to $r\le y$. For $y<1$ use zero.

Retain the correction terms for primes $3,7,11,19,23,31$, truncating their exponents at $14,5,4,3,3,2$, respectively. For each retained product $d$ let $w_d$ be its correction coefficient divided by $d$, $W_0=\sum w_d$, and $\mu=\sum w_d\log d/W_0$. Positivity and Jensen's inequality for $z\mapsto (z_+)^{3/2}$ give
$$
 G(y)\ge (W_0\sqrt{2/3}/3)(\log y-\mu)_+^{3/2}
 \ge (3/8)(\log y-1.3)_+^{3/2}.
$$
The rational certificate gives $W_0>1.3916$ and $\mu<1.3$.

## Integrating the counting bound

By Tonelli, $\sum_{p\in A,p>M}1/p=\int_M^\infty A_M(x)\,dx/x^2$. Write $K=1/8+1/256+1/M$. The separate $Q$ term integrates to $1/(8\sqrt M)$. For $2^k\le x<2^{k+1}$ with $23\le k<48$, use the explicit lower bound $G(2^{\lfloor k/2\rfloor-4})$. The certificate rounds each multiplicative sieve weight down to a multiple of $2^{-48}$ at every multiplication, then rounds each reported sum down to a multiple of 0.01. It gives
$$
 K(0.694)\sum_{k=23}^{47}G(2^{\lfloor k/2\rfloor-4})^{-1}<0.144.
$$
For $x\ge2^{48}$, the analytic lower bound integrates to at most
$$
 \frac{4K}{(3/8)\sqrt{20\log2-1.3}}<0.390.
$$
Here $0.69<\log2<0.694$. Combining all terms, the rational upper bound in the certificate is below $17/25=0.68$. This bounds $\log\prod_{p\mid n,\ p\text{ odd}}(1+p^{-e_p})$, by $\log(1+t)\le t$. For $a\ge8$ the required logarithm is at least $\log(512/257)>0.68$, as seen from the first two terms of the positive series for $2\operatorname{arctanh}(255/769)$.

For $a<8$ each odd component contributes exactly one factor of 2 to its successor. There are exactly $a+1\le8$ odd components. Each component is at least 17, since 5 and 13 must have even exponents. For $2\le a<8$ their product of abundancy factors is at most $(18/17)^8<8/5$, strictly below the required value $2^{a+1}/(2^a+1)$. For $a=1$, the seed $2^a+1=3$ already divides $2n$. This excludes every value of $a$.

## A uniform bound when primes 3 modulo 4 are present

In fact, if $E=\{q:q\mid n,\ q\text{ prime},\ q\equiv3\pmod4\}$, then
$$
                    s=\sum_{q\in E}\frac1q>\frac1{65536}.
$$
This holds for all exponents of the odd prime factors. Suppose to the contrary that $s\le 1/65536$. Delete the primes in $E$ from the sieve defining $G$ and denote the resulting denominator by $G_E$. Splitting each squarefree modulus into its part supported on $E$ and its coprime part, and extending the sum over the former to all its possible divisors, gives
$$
 G(y)\le G_E(y)\prod_{q\in E}(1-2/q)^{-1}\le 2G_E(y).
$$
Indeed $-\log(1-2/q)\le 2/(q-2)\le6/q$, and $6s<\log 2$.

Fix $q\in E$. Consider the positive integers $k$ such that $qk-1$ is prime and every prime divisor of $k$ that is 3 modulo 4 belongs to $E$. Their reciprocal sum is less than 150, uniformly in $q,E$. To see this, let $D(x)$ count these integers up to $x$ and put $Q=x^{1/4}$. For $k>Q$ every odd prime $l\le Q$ outside $E$ excludes the class $k=q^{-1}\pmod l$, since $qk-1>Q$. Those $l\equiv3\pmod4$ also exclude $k=0\pmod l$. Thus for $x\ge X=2^{24}$, the same arithmetic large sieve gives
$$
 D(x)\le Q+(x+Q^2+1)/G_E(Q)
       \le x^{1/4}+256x/(\log x)^{3/2}.
$$
Here $\log x\ge16$, so $\log Q-1.3\ge(\log x)/8$, and $x+Q^2+1\le2x$. Up to $X$ the harmonic sum is at most $1+\log X<18$. Above $X$, integrate the displayed bound against $dx/x^2$. The first term integrates to less than 2 and the second to $512/\sqrt{\log X}\le128$. This gives the claimed uniform bound.

For a component $p^{e_p}$ with $p\equiv1\pmod4$, the weight already counted in the estimate below 0.68 is $1/p$ on $A$ and $1/p^2$ off $A$. It suffices to add weight for primes outside $A$ with $e_p=1$. Every such prime has an exceptional divisor $q\in E$ of $p+1$. Indeed, this is part of the definition when $p\equiv1\pmod8$, and follows from $(p+1)/2\equiv3\pmod4$ otherwise. All odd factors of $p+1$ divide $n$ by the balance equation. Writing $p=qk-1$ puts $k$ in the preceding sieve, with $1/p\le 2/(qk)$. The sum of additional weights over these primes is at most $300s$, allowing repetitions in the upper bound. The primes in $E$ themselves contribute at most $s$. Consequently
$$
 \log\prod_{p\mid n,\ p\text{ odd}}(1+p^{-e_p})
 <0.68+301/65536<\log(512/257).
$$
This excludes $a\ge8$. For smaller $a$, none of $3,7,11$ belongs to $E$. A component equal to 5 or 13 forces 3 or 7, respectively, by its successor. Hence all odd components are at least 17. Each successor contributes at least one factor of 2, so there are at most $a+1\le8$ odd components, and the earlier small-exponent argument applies.

In particular, some prime $q\equiv3\pmod4$ dividing $n$ satisfies $q<65536(a+1)$. This follows from $s\le |E|/\min E$ and the bound on the number of odd prime factors. The quantitative statement still permits unbounded $a$.

## Verification status

The companion Python program checks the finite sieve, the rational constants, and the final strict inequalities. The Lean theorem `ClosedSupport.three_mod_four_of_mass` deduces the existence of a prime divisor 3 modulo 4 for every unitary perfect number from the explicit finite-product inequality `ClosedSupport.MassEstimate`. Its axiom audit reports `propext`, `Classical.choice`, and `Quot.sound`. The proof of that inequality and the quantitative strengthening in the preceding section are written arguments using the published arithmetic large sieve. [Lean proof](pure_support_levels.lean)

Subbarao and Warren's Lemma 1 gives the count of odd prime factors in terms of the binary exponent, and their Theorem 3 proves finiteness at each fixed binary exponent. [*Unitary Perfect Numbers* (1966)](https://doi.org/10.4153/CMB-1966-018-4)
