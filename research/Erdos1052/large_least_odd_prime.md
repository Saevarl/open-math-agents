# Large least odd prime factors force highly divisible exponents

Let $n=2^a\prod_{p\in S}p^{e_p}$ be unitary perfect, with $S$ its set of odd prime divisors and $L=\min S$. Fix an integer $D\ge1$. Along any sequence of such numbers with $L\to\infty$,
$$
 \liminf \frac{1}{\log\log L}
   \sum_{\substack{p\in S\\2^D\mid e_p}}\frac1p
 \ \ge\ \frac1{1+2^{D-1}}.
$$
In particular, if the powers of 2 dividing the odd-prime exponents are bounded, there is a bound for the least odd prime. The conclusion also applies when the total reciprocal sum of primes with exponents divisible by one fixed $2^D$ is bounded. This is a restriction on a hypothetical sequence. The conclusion extends past any prescribed finite set of small primes, as proved below. Finiteness itself remains open.

## A sieve for each exponent class

Fix $d\ge0$, write $m=2^d$, and fix an upper cutoff $T\ge L$. Put $S_T=S\cap[1,T]$ and $H_T=\sum_{p\in S_T}1/p$. For $L\le x\le T$, consider primes $p\in S$ with $p\le x$ and $v_2(e_p)=d$. If an odd prime $l\le\sqrt{x}$ is outside $S_T$, then $l\nmid n$ and $p\not\equiv0\pmod l$. Also $p^m+1\mid p^{e_p}+1\mid2n$, since $e_p/m$ is odd and the unitary product formula holds. Thus these $p$ avoid every root of $X^m=-1$ modulo $l$. At primes $l\equiv1\pmod {2m}$ there are exactly $m$ such roots because the multiplicative group of the finite field is cyclic. They are distinct from zero. We use just the zero restriction for the other primes.

Discard the finitely many primes $l\le 2(m+1)$. On the remaining primes use $\nu_l=1+m\mathbf{1}_{l\equiv1\bmod{2m}}$. For full moduli write
$$
 G(y)=\sum_{b\le y\ {\rm squarefree}}\prod_{l\mid b}\frac{\nu_l}{l-\nu_l},
$$
with weight zero at discarded primes. The same denominator with primes of $S_T$ deleted is $G_T(y)$. For any fixed $\epsilon>0$ and sufficiently large $L$,
$$
 G(y)\le G_T(y)\prod_{l\in S_T}(1-\nu_l/l)^{-1}
 \le G_T(y)\exp((1+\epsilon)(m+1)H_T).
$$
The first inequality follows by extracting the part of $b$ supported on $S_T$ and extending its Euler product. The second uses $l\ge L$ at every deleted prime.

For completeness, $G(y)\gg_m(\log y)^2$. Put $z=y^\eta$ for a sufficiently small fixed $\eta>0$ depending on $m$, and consider all squarefree products of the retained primes up to $z$, with weight $g(b)=\prod_{l\mid b}\nu_l/(l-\nu_l)$. Their total weight is $W=\prod_{l\le z}(1-\nu_l/l)^{-1}$. Weighted by $g(b)/W$, inclusion of each $l$ has probability $\nu_l/l$. Hence
$$
 \mathbb E\log b=\sum_{l\le z}\nu_l\log l/l\ll_m\log z.
$$
For the last estimate one can use $\sum_{p\le z}(\log p)/p\le 2\log z$ for $z\ge2$, which follows from $\lfloor z/p\rfloor\ge z/(2p)$ and $\sum_{p\le z}\lfloor z/p\rfloor\log p\le\log(\lfloor z\rfloor!)$. Choose $\eta$ so the expectation is at most $(\log y)/2$. At least half the weight lies on $b\le y$. Finally,
$$
 \log W\ge \sum_{l\le z}\nu_l/l
 = \left(1+\frac{m}{\varphi(2m)}\right)\log\log z+O_m(1)
 =2\log\log z+O_m(1).
$$
Here the sum is over retained primes and $\varphi(2m)=m$. The reciprocal estimate follows by taking logarithms in Mertens' theorem in arithmetic progressions. [K. S. Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Montgomery's arithmetic large sieve, with $Q=\sqrt x$, now bounds the count by $C_{m,\epsilon}\exp((1+\epsilon)(m+1)H_T)x/(\log x)^2$ for all $L\le x\le T$. Every prime being counted belongs to $S_T$, so the zero restriction at a retained modulus has no small-prime exception. Partial summation, including the endpoint count divided by $T$, gives
$$
 \sum_{\substack{p\in S_T\\v_2(e_p)=d}}\frac1p
 \ll_{m,\epsilon}\frac{\exp((1+\epsilon)(m+1)H_T)}{\log L}. \tag{1}
$$
Only moduli at most $T$ were used. This matters because a divisor of $p^m+1$ can be larger than $T$. [Montgomery's inequality as stated in Croot and Elsholtz, Theorem 1](https://ecroot.math.gatech.edu/gallagher.pdf)

## Why the support must cross the threshold

Write $H=\sum_{p\in S}1/p$. First, for every $\beta<1/2$ one has $H>\beta\log\log L$ for sufficiently large $L$. Otherwise apply (1) with $T=\max S$, $d=0$, and $\epsilon$ small enough that $2(1+\epsilon)\beta<1$. The reciprocal sum for odd exponents, including every exponent one, would tend to zero. All exponents at least two contribute at most $\sum_{k\ge L}1/k^2$ to the log of the odd abundancy. This would contradict
$$
 \sum_{p\in S}\log(1+p^{-e_p})
 =\log\frac{2^{a+1}}{2^a+1}\ge\log(4/3),
$$
since every unitary perfect number is even. [Subbarao and Warren, Theorem 1 and the product formula](https://doi.org/10.4153/CMB-1966-018-4)

Now fix $0<\alpha<1/(1+2^{D-1})$. The last bound guarantees a first prime $T\in S$ at which the partial reciprocal sum reaches $\alpha\log\log L$. Its overshoot is at most $1/L$. Choose $\epsilon>0$ so $(1+\epsilon)(1+2^{D-1})\alpha<1$. By (1), for each $d=0,\ldots,D-1$ the reciprocal sum in that class up to $T$ tends to zero. These finitely many classes exhaust the exponents not divisible by $2^D$. The remaining primes up to $T$ therefore contribute at least $\alpha\log\log L-o(1)$. Taking $\alpha$ up to the stated constant proves the assertion.

## Removing any fixed finite set of primes

Fix a finite set $F$ of odd primes. The same liminf bound holds with $L=\min(S\setminus F)$ and with primes of $F$ omitted from the sum, along any sequence for which this minimum exists and tends to infinity. In the sieve, discard $F$ at the outset, at a constant multiplicative cost depending on $F$ and $d$. Use $S_T=(S\setminus F)\cap[1,T]$. Equation (1) holds with these conventions.

The only other change is the lower bound on the abundancy contributed outside $F$. This contribution stays bounded away from 1 along the sequence. To prove this, suppose it tends to 1 on a subsequence. The binary exponents tend to infinity since there are only finitely many unitary perfect numbers with a given binary exponent. For each of the finitely many primes of $F$, take a further subsequence on which it is absent, has a fixed positive exponent, or has exponent tending to infinity. The unitary balance now forces the product over the fixed positive exponents to equal 2. For a product of $k$ odd prime-power components this is impossible. With $k\ge2$, the numerator $\prod(p^{e_p}+1)$ is divisible by 4 and twice the denominator is 2 modulo 4. With $k=0$ or $k=1$, the product is strictly less than 2. This contradiction supplies the positive logarithmic gap needed in the threshold argument. [Subbarao and Warren, Theorem 3](https://doi.org/10.4153/CMB-1966-018-4)

For example, fix $D$ and $K$ and restrict to numbers for which the reciprocal sum over odd primes with $2^D\mid e_p$ is at most $K$. For each fixed finite $F$, there is then a finite bound, depending on $F,D,K$, for the least odd prime divisor outside $F$ whenever one exists. Taking $F=\{3\}$ gives a bound on a prime divisor other than 2 and 3, even in a family where every member is divisible by 3.

This is a written proof using published sieve inequalities. It has not been formalized in Lean. Related sieve results for the ordinary divisor sum are in [Fletcher, Nielsen and Ochem, *Sieve Methods for Odd Perfect Numbers*](https://mathdept.byu.edu/~pace/OPNSieves_web.pdf).
