# Valuations at fixed primes and the reciprocal sum of the whole support

For a unitary perfect number $n$, write $S$ for its set of odd prime divisors and $e_p=v_p(n)$, taking $e_p=0$ when $p$ is absent. Define
$$
 H=\sum_{p\in S}1/p,\qquad H_D=\sum_{p\in S,\ 2^D\mid e_p}1/p
$$
for an integer $D\ge1$. In particular, $H_1$ counts the odd primes occurring to an even positive exponent.

For every fixed odd prime $l$ the following holds with a constant depending only on $l$:
$$
 H\le lH_1+\log\log(3+v_l(n))+O_l(1). \tag{1}
$$
Thus along any sequence with $H\to\infty$ and bounded $H_1$, the exponent of *every* fixed odd prime tends to infinity. This includes the prime 3, regardless of whether one initially assumes it divides $n$.

More generally, choose distinct odd primes $l_0,\ldots,l_{D-1}$ satisfying $2^{d+1}\mid l_d-1$. Put $V=\sum_d v_{l_d}(n)$ and
$$
 Q=2^D\prod_d l_d,\qquad
 \rho=\frac{\prod_{d=0}^{D-1} 2^d}{\varphi(Q)}.
$$
Then
$$
 H\le (1+\rho^{-1})H_D+\log\log(3+V)+O_{D,l_0,\dots,l_{D-1}}(1). \tag{2}
$$
For example, if $H\to\infty$ and $H_D$ is bounded, then the largest valuation among *any* $D$ fixed distinct primes congruent to 1 modulo $2^D$ tends to infinity. The assertions give necessary conditions on a hypothetical unbounded family. They do not give an upper bound on its binary exponent.

## Building the progressions

Let $\mathcal C$ consist of primes $r\equiv1\pmod{2^D}$ satisfying $r^{2^d}\equiv-1\pmod {l_d}$ for every $0\le d<D$. The unit group of each prime field is cyclic, so there are exactly $2^d$ admissible residues at $l_d$. The Chinese remainder theorem gives $\prod_d2^d$ reduced residue classes modulo $Q$. Mertens' estimate for these progressions gives
$$
 \sum_{r\le z,\ r\in\mathcal C}1/r=\rho\log\log z+O_{D,l_0,\ldots,l_{D-1}}(1).
$$
For $D=1$ this is the familiar class $-1\bmod l_0$ among odd primes. [Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Among the members of $\mathcal C\cap S$ with $2^D\nmid e_r$ there are at most $V$ primes. For such $r$, put $d=v_2(e_r)<D$. Then $l_d\mid r^{2^d}+1\mid r^{e_r}+1$. The product of all the unitary successors is $2n$, so the members assigned to $l_d$ are at most $v_{l_d}(n)$ in number. This counting step is formalized in [valuation_sieve.lean](valuation_sieve.lean). Related uses of exponent budgets and progressions in the ordinary odd-perfect-number problem appear in [Fletcher, Nielsen and Ochem](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf).

The exceptions lie in $\mathcal C$ itself. Any $V$ distinct primes of $\mathcal C$ have reciprocal sum at most $\rho\log\log(3+V)+O_{D,l_0,\ldots,l_{D-1}}(1)$. For primes up to $\max(3,V)$ use Mertens in these specific progressions. The at most $V$ larger ones contribute at most 1. Thus
$$
 \sum_{r\in\mathcal C\cap S}1/r\le A+O(1),
 \qquad A=H_D+\rho\log\log(3+V). \tag{3}
$$

## Sieving each remaining exponent class

Fix $d<D$ and set $m=2^d$. To count $p\in S$, $p\le x$, with $v_2(e_p)=d$, discard $p\le\sqrt x$ temporarily. For every odd prime modulus $r\le\sqrt x$ the remaining primes avoid zero modulo $r$. When $r\in\mathcal C\setminus S$, they also avoid all $m$ roots of $X^m=-1$ modulo $r$: such an $r$ cannot divide $p^m+1$, which divides $p^{e_p}+1\mid2n$. The required roots exist since every $r\in\mathcal C$ is 1 modulo $2^D$.

Use $\nu_r=1+m\mathbf 1_{r\in\mathcal C\setminus S}$ for the number of forbidden residues and discard the finitely many $r\le2(m+1)$. Before any support exceptions the product $\prod_{r\le z}(1-\nu_r/r)^{-1}$, with the extra roots at *all* $r\in\mathcal C$, is $\gg (\log z)^{1+m\rho}$. At $r\in\mathcal C\cap S$, retaining just the zero class costs $\log((r-1)/(r-m-1))=m/r+O_m(r^{-2})$ in the logarithm. By (3) the resulting product is $\gg e^{-mA}(\log z)^{1+m\rho}$.

For completeness, put $Y=\lfloor\sqrt x\rfloor$ and $z=Y^{1/(8(m+1))}$. In the normalized product measure on squarefree products $b$ of the retained primes through $z$, with weights $\prod_{r\mid b}\nu_r/(r-\nu_r)$, the inclusion probability of each $r$ is $\nu_r/r$. The expected $\log b$ is at most $2(m+1)\log z$, since $\sum_{r\le z}(\log r)/r\le2\log z$. At least half the weight is therefore on $b\le Y$ and contributes to the arithmetic large-sieve denominator. Its lower bound and Montgomery's inequality give
$$
 N_d(x)\ll e^{mA}\, x/(\log x)^{1+m\rho}.
$$
The discarded $\sqrt x$ terms are absorbed into this bound. All constants here depend only on the fixed moduli and $D$. Partial summation to infinity yields, for $X\ge3$,
$$
 \sum_{p\in S,\ p>X,\ v_2(e_p)=d}1/p
 \ll e^{mA}/(\log X)^{m\rho}. \tag{4}
$$
[Montgomery's arithmetic large sieve, stated in Croot and Elsholtz, Theorem 1](https://ecroot.math.gatech.edu/gallagher.pdf)

Choose $\log\log X=A/\rho+1$. Each of the $D$ sums in (4) is $O(1)$. The primes up to $X$, over all classes combined, have reciprocal sum at most $\log\log X+O(1)$. Beyond $X$ the deep-exponent class contributes at most $H_D$. Adding the bounds proves (2). For $D=1$ one has $\rho^{-1}=l_0-1$, giving (1).

The [simultaneous approximation construction](local_approximation.md) tests the regime where all fixed prime valuations diverge and $H_1=0$. It gives deficient numbers passing every prescribed finite collection of local tests, with a single prime left in the reduced denominator of their normalized abundancy.

## Bounds on whole odd prime-power components

Order the odd prime powers $p^{e_p}\parallel n$ by their **values**, and let $Q_j$ be the $j$th one when it exists. For every fixed $j,D$ and choice of the witness primes above,
$$
 \log Q_j\ll_{j,D,l_0,\ldots,l_{D-1}} e^{H_D/\rho}\log(3+V). \tag{5}
$$
For one odd prime $l$ this gives
$$
 \log Q_j\ll_{j,l} e^{(l-1)H_1}\log(3+v_l(n)).
$$
For fixed $j,D$ and bounded $H_D$, each $Q_j$ is therefore at most a fixed power of $3+V$. In particular, if all odd exponents are odd and $v_3(n)$ is bounded, then $Q_j$ has a uniform bound for every fixed $j$. The same conclusion holds if every odd prime exponent is at most a fixed $E$, allowing all parities. For this case choose $2^D>E$ and any fixed system of witnesses. Then $H_D=0$ and $V\le DE$. Neither conclusion requires a bound for the exponent of 2.

To prove (5), discard the first $j-1$ components. Uniformly for all sufficiently large binary exponents, the remaining odd components contribute at least $\delta_j>0$ to the log of unitary abundancy. Indeed, the possible products of at most $j-1$ factors from the compact set $\{1\}\cup\{1+1/t:t\ge3\text{ odd}\}$ form a compact set missing 2. A product with at least two nontrivial factors has numerator divisible by 4 and odd denominator, while a product with at most one is at most $4/3$. The full odd product tends to 2 as the binary exponent increases. Bounded binary exponents give only finitely many unitary perfect numbers and are absorbed by increasing the constant. [Proof of the compact gap and the fixed-exponent finiteness reference](small_odd_prime_factors.md)

Put $T=Q_j$. Among the remaining components the primes $p\le\sqrt T$ contribute at most $T^{-1/2}$ in total, since each entire component is at least $T$. The repeated primes $p>\sqrt T$ contribute $O(T^{-1/2})$ by comparison with the sum of the reciprocal squares of integers. The simple primes $p>\sqrt T$ belong to the class $d=0$ in (4), so their contribution is at most $C e^A/(\log T)^\rho$. Hence
$$
 \delta_j\le O(T^{-1/2})+ C e^A/(\log T)^\rho.
$$
This proves (5), including bounded $T$ upon increasing the constant.

It follows that a hypothetical infinite sequence of distinct solutions with bounded odd exponents contains a subsequence sharing infinitely many fixed exact odd prime powers in the following sense: for each $j$, the first $j$ components eventually stabilize along the subsequence. Indeed the number of odd components tends to infinity by the fixed-number-of-prime-factors finiteness theorem, and each sorted component takes only finitely many values by (5). The limit has odd abundancy product 2. To see the product identity, the same estimate bounds the total contribution of all components of value at least $T$ uniformly by $O(T^{-1/2})+C/(\log T)^\rho$ in this bounded-exponent family. The binary exponents tend to infinity. These conclusions also hold for any family with bounded $V$ and bounded $H_D$.

The [successor-chain count](successor_chains.md) strengthens the tail bound when the number of even-exponent exceptions is bounded. The [binary valuation estimates](binary_valuation_scales.md) also treat bounded odd exponents of arbitrary parity and identify which primes can supply the valuation at a growing cutoff.
