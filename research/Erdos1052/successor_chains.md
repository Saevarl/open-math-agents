# Large prime factors forced by chains of unitary successors

Write $a=v_2(n)$ for a unitary perfect number $n$ and $P(n)$ for its largest odd prime factor. Fix an odd prime $l$ and nonnegative integers $V,K$. Consider the family
$$
 v_l(n)\le V,\qquad
 \#\{p\mid n:p\text{ odd and }v_p(n)\text{ even}\}\le K.
$$
The number and sizes of the odd exponents may vary without restriction. For every fixed $A>0$, uniformly in this family,
$$
 \#\{p\mid n:p\le x\}\ll_{l,V,K,A}\frac{x}{(\log x)^A}\qquad(x\ge3). \tag{1}
$$
In particular for fixed $B,D\ge0$, with $X=a(\log a)^B$, the primes at most $X$ supply only $O_{l,V,K,B,D}(a/(\log a)^D)$ of the $a+1$ binary factors. The odd unitary abundancy contributed by primes above $X$ tends to 1. This controls the distribution of the valuation among the primes, uniformly even with arbitrarily many repeated odd-exponent prime factors. Stewart's cyclotomic theorem separately ensures the existence of a prime above this scale in every unitary perfect number with large $a$, directly from $2^a+1$. [Stewart, Theorem 1.1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf)

The proof follows successive largest prime factors of $p+1$. Ford used a largest-factor step and a sieve for linear forms at $p-1$ in Lemma 2.1 of his paper. Here the sign is reversed, the chain length is arbitrary but fixed, and a bounded exceptional set may vary with $n$. The proof below uses only a logarithmic saving at each step. [Kevin Ford, *Sieving very thin sets of primes, and Pratt trees with missing primes*](https://www.ford126.web.illinois.edu/wwwpapers/recurs.pdf)

## A finite set of primes with successor closure

Let $S$ be a finite set of primes containing 2. Assume $\sum_{p\in S}1/p\le H$ and that there is an exceptional set $F\subseteq S$ of at most $K+1$ primes containing 2. For $p\in S\setminus F$ suppose every prime factor of $p+1$ belongs to $S$. We prove (1) with constants depending only on $H,K,A$.

For the unitary application take $S$ to be the prime factors of $n$, and $F$ to consist of 2 and the odd prime divisors occurring to even exponent. At each remaining prime $p$, the integer $p+1$ divides $p^{v_p(n)}+1$, which divides $2n$. The [valuation sieve, inequality (1)](valuation_sieve.md) gives a uniform $H$, since its even-exponent reciprocal sum is at most $K/3$. Closure at odd prime factors is [verified in Lean](successor_chains.lean).

Let $\mathcal M$ be the positive integers all of whose prime factors lie in $S$. Its total reciprocal weight satisfies
$$
 \sum_{m\in\mathcal M}m^{-1}=\prod_{p\in S}(1-p^{-1})^{-1}\ll e^H. \tag{3}
$$
The constant is absolute by convergence of the reciprocal squares.

## Following a chain in a dyadic interval

Fix an integer $L>A+1$. For large $x$ set $\gamma=1/((4L+20)\log\log x)$. Start at a prime $x/2<p_0\le x$ in $S$. At step $i<L$ stop if $p_i\in F$. Otherwise let $p_{i+1}$ be the largest prime divisor of $p_i+1$. Stop if $p_{i+1}\le(p_i+1)^\gamma$. In the continuing case write
$$
 p_i=m_{i+1}p_{i+1}-1.
$$
Here $p_{i+1}\in S$ and $m_{i+1}\in\mathcal M$. All primes along a continuing chain exceed $(x/2)^{\gamma^L}$, which tends to infinity. In particular $p_{i+1}$ is odd, each $m_{i+1}\ge2$, and $p_{i+1}<p_i$.

For a fixed prefix of multipliers let $D_i=\prod_{h=1}^i m_h$. The identity $p_0=D_i p_i-b$ holds with $0\le b<D_i$ by induction, including $D_0=1$. Thus with $T=x/D_i$ one has $T/2<p_i\le T+1$ and $\log T\gg \gamma^L\log x$ on any contributing prefix. Summing $1/D_i$ over prefixes, even allowing every tuple from $\mathcal M^i$, costs at most the $i$th power of (3).

If a chain stops at $p_i\in F$, there are at most $K+1$ possibilities for $p_i$. For each one, $D_i\le 2x/p_i$. For $i\ge1$ the number of ordered $i$-tuples with product at most $Z$ is at most $Z(1+\log Z)^{i-1}$ by summing over the first $i-1$ factors. The multipliers and terminal prime determine $p_0$. Since $p_i>(x/2)^{\gamma^L}$, all these stops contribute $O_{K,L,A}(x/(\log x)^A)$. For $i=0$ their count is at most $K+1$.

At a smooth stop, all prime divisors of $p_i+1\le3T$ are at most $z=(3T)^\gamma$. For a fixed multiplier prefix the number of possibilities is at most
$$
 (3T)^s\prod_{p\le z}(1-p^{-s})^{-1}
 \ll T e^{-1/\gamma}(\log z)^{C},\qquad s=1-1/\log z.
$$
Indeed $p^{-s}\le e/p$ on this range and $s\ge3/4$ for large $x$, so the higher powers in the logarithm of the Euler product contribute $O(1)$. The Euler product permits $C=3$ by Mertens since $e<3$. Thus $e^{-1/\gamma}=(\log x)^{-4L-20}$ makes the bound $O_L(T/(\log x)^{2L})$. Sum over prefixes using (3).

## Sieving the chains that reach length L

Fix all $L$ multipliers of a surviving chain and put $T=x/D_L$. All $L+1$ primes are integral linear forms $A_j t-b_j$ in $t=p_L$, with $A_L=1,b_L=0$. The recursion gives
$$
 A_j=m_{j+1}A_{j+1},\qquad b_j=m_{j+1}b_{j+1}+1,\qquad
 b_j/A_j=b_{j+1}/A_{j+1}+1/A_j.
$$
The forms have pairwise distinct rational roots. This strict inequality under extension by any nonempty prefix is formalized in [successor_chains.lean](successor_chains.lean). Let $\Delta$ be the product of all leading coefficients and all absolute pairwise determinants. It is a positive integer at most $(3x)^{O_L(1)}$, since $0\le b_j<A_j\le D_L\le 2x$.

For any prime $r>2(L+1)$ not dividing $\Delta$, these forms have exactly $L+1$ distinct zeros modulo $r$. We sieve $t$ in $(T/2,T+1]$ using only such moduli through $z=Y^{1/(8(L+1))}$, $Y=\lfloor\sqrt T\rfloor$. Each prime form value is at least $t>z$, so all of these zeros are forbidden. Mertens' theorem and removal of the primes dividing $\Delta$ give
$$
 \prod_{r\le z,\ r>2(L+1),\ r\nmid\Delta}
 (1-(L+1)/r)^{-1}\gg_L
 \frac{(\log z)^{L+1}}{(\log\log x)^{L+1}}.
$$
For the loss, $\sum_{r\mid\Delta}1/r\le \log\log\log x+O_L(1)$ for large $x$. Split at $\log(3\Delta)$, applying Mertens below and bounding the number of larger prime divisors by $\log(3\Delta)/\log 2$. The case $\Delta=1$ has no loss.

For clarity, the large-sieve denominator through $Y$ contains at least half this product. In the normalized Euler-product weights the expected log of the squarefree modulus is $\sum_{r\le z}(L+1)\log r/r\le2(L+1)\log z$ for large $z$. Markov's inequality puts at least half the weight on moduli at most $Y$. The arithmetic large sieve now bounds the count of terminal $t$ by
$$
 \ll_L T\frac{(\log\log x)^{L+1}}{(\log T)^{L+1}}
 \ll_L \frac{x}{D_L}\frac{(\log\log x)^{O_L(1)}}{(\log x)^{L+1}}.
$$
[Montgomery's arithmetic large sieve as stated in Croot and Elsholtz, Theorem 1](https://ecroot.math.gatech.edu/gallagher.pdf)

Summing by (3) and including both kinds of stops proves the dyadic bound. Summing dyadically down to $\sqrt x$ and bounding the remaining primes trivially proves (1).

## Where the binary factors and the real abundancy come from

Taking the 2-adic valuation of the exact unitary identity gives
$$
 a+1=\sum_{p\mid n,\ p\text{ odd}}v_2(p^{v_p(n)}+1).
$$
For odd $e$, the alternating quotient $(p^e+1)/(p+1)$ is odd. For even $e>0$, $p^e+1\equiv2\pmod8$. Every summand is thus at most $\log_2(p+1)$. Fix $B,D\ge0$ and let $X=a(\log a)^B$ for large $a$. By (1) with $A>B+D+2$, the sum of the valuations coming from $p\le X$ is $O_{l,V,K,B,D}(a/(\log a)^D)$. Meanwhile partial summation in (1) gives, for every $D>0$,
$$
 \sum_{p\mid n,\ p>X}\log(1+p^{-v_p(n)})
 \ll_{l,V,K,D} (\log X)^{-D}.
$$
Consequently almost the entire binary valuation is supplied above $X$ while the odd unitary abundancy factor above $X$ tends to 1.

## If the number of exceptional primes grows

The dependence on the exceptional set in the stopping argument is explicit. Fix an integer $L\ge2$ and assume just a uniform bound $H$ on the reciprocal sum of $S$. There is a constant $c_L>0$ such that, for large $x$, with $Z=\exp(c_L\log x/(\log\log x)^L)$ and $K_x=\#(F\cap[Z,x])$,
$$
 S(x)\ll_{H,L}\frac{x}{(\log x)^L} + K_x x/Z. \tag{4}
$$
To see this, choose the chain length $L$ in the proof and sum dyadic intervals above $\sqrt x$. Every terminal prime in those intervals is at least $\exp(c'_L\log x/(\log\log x)^L)$ for some $c'_L>0$. Use $c_L<c'_L/2$, so the polynomial logarithmic factors from counting multiplier tuples are absorbed in the ratio between this threshold and $Z$. This also handles the $i=0$ exceptional stops. The smooth and full-chain estimates are $O_{H,L}(x/(\log x)^L)$ after absorbing their powers of $\log\log x$. The primes below $\sqrt x$ fit inside that bound.

For example, suppose the odd exponents are all at most a fixed $E$, and at least $\eta a$ of the binary valuation comes from primes at most $x=C a(\log a)^B$, for fixed $\eta,C>0$, $B\ge0$. The [joint valuation sieve](valuation_sieve.md) supplies a uniform $H$ by taking $2^D>E$. Each such prime contributes at most $\log_2(x+1)$ binary units. Hence $S(x)\gg x/(\log x)^{B+1}$. Apply (4) with any fixed integer $L>B+1$, $L\ge2$. On decreasing $c>0$ to absorb logarithmic factors, at least
$$
 \exp\!\left(\frac{c\log a}{(\log\log a)^L}\right)
$$
distinct odd primes between this quantity and $x$ must occur to even exponents. This conditional conclusion allows an unbounded number of exceptions and locates them at a scale that grows with the binary exponent. The [weighted sieve](binary_valuation_scales.md) also shows that the hypothesized concentration is impossible for $B<2$ in this bounded-exponent family.
