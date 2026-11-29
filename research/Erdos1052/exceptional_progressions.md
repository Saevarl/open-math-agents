# Exceptional prime divisors and highly divisible exponents in arithmetic progressions

Let $n$ be unitary perfect, $a=v_2(n)\ge7$ and $e_p=v_p(n)$. Write $E$ for the prime divisors above 3 that repeat or are 2 modulo 3. In each of the following cases take $L$ to be the indicated prime.

* The least member of $E$.
* The third member of $E$ when $9\mid n$.
* The least repeated odd prime other than 3 when $v_3(n)\in\{2,3,4\}$, or when either 5 or 7 is absent.

Fix $D\ge1$ and a reduced residue class $b\pmod q$ with $2^D\mid q$ and $b\equiv1\pmod{2^D}$. Write $\rho=1/\varphi(q)$. Uniformly over the indicated numbers,
$$
 \sum_{\substack{p\mid n,\ p\ge L,\ p\equiv b\pmod q\\2^D\mid e_p}}\frac1p
 \ \ge\ \rho\log\log L-O_{q,D}(1). \tag{1}
$$
Consequently a bound on this reciprocal sum for just one such progression gives an absolute bound on $L$ in that family. If $L$ tends to infinity, the number $k$ of prime divisors in this sum satisfies $\log k\gg_{q,D}(\log L)^2$. In particular these conclusions force divisibility conditions simultaneously on the base and on its exponent. Taking $b=1$ allows any prescribed multiple of $2^D$ to divide $p-1$.

## Two estimates on the primes below and above L

In each case there is an absolute constant $K$ such that the odd prime divisors below $L$ have reciprocal sum at most $K$. There are at most two repeated odd primes there besides 3. The total reciprocal sum of the odd primes appearing to the first power is at most $2\log 2$ by the unitary abundancy formula.

For sufficiently large $L$ the simple prime divisors $p\ge L$ have reciprocal sum at least an absolute $\eta>0$. For the first two choices and $v_3(n)=2,3,4$ this follows from the strict abundancy bound on the prefix already established. For the third choice with 5 or 7 absent, apply the new graph calculation just to the components below $L$. Every simple parent is smaller than its child, so the prefix is closed under taking simple parents other than 3 and contains no member of the set of repeated bases outside 3. The missing-prime upper bounds for $v_3(n)=1$ or $v_3(n)\ge5$ give a uniform strict gap below 2. If 3 is absent, every simple prime is 1 modulo 3, and only Mersenne roots occur in the prefix. The same gap follows from the bound $M<1.322$. All repeated odd components above the cutoff contribute only $O(1/L)$ to the log abundancy. [Earlier prefix bounds](exceptional_mass.md#how-small-an-exceptional-prime-must-occur), [the missing-prime bounds](three_smooth_sources.md)

## Sieving with the same progression in every exponent class

Let $\mathcal B$ consist of primes in the chosen class. For $T\ge L$ put $H(T)=\sum_{p\in\mathcal B,\ p\mid n,\ L\le p\le T}1/p$. For $d<D$ put $m=2^d$. We claim
$$
 \sum_{\substack{p\mid n,\ L\le p\le T\\ v_2(e_p)=d}}\frac1p
 \ \ll_{q,D}\ \frac{\exp(mH(T))}{(\log L)^{m\rho}}. \tag{2}
$$
The sum on the left includes all reduced residue classes.

For $L\le x\le T$ count the indicated prime divisors up to $x$, discarding $p\le\sqrt{x}$ temporarily. At every prime modulus $l\le\sqrt x$ they avoid zero. For $l\in\mathcal B$ outside the support of $n$ they also avoid the $m$ roots of $X^m=-1\pmod l$. Indeed $2m\mid l-1$ since $d<D$, and $p^m+1\mid p^{e_p}+1\mid2n$. Ignore the finitely many moduli $l\le 2(m+1)$. With $Q=\lfloor\sqrt x\rfloor$, take $z=Q^{1/(8(m+1))}$. Giving all $l\in\mathcal B$ the extra $m$ exclusions would make the sieve Euler product through $z$ at least a constant times $(\log z)^{1+m\rho}$, by Mertens' theorem in progressions. For $l\in\mathcal B$ dividing $n$, retaining just zero costs $\log((l-1)/(l-m-1))=m/l+O_m(l^{-2})$ in its logarithm. The support below $L$ costs $O_D(1)$, and the rest costs at most $mH(T)+O_D(1)$.

For the squarefree denominator weights $\prod_{l\mid h}\nu_l/(l-\nu_l)$, normalized over products of primes through $z$, each prime is included with probability $\nu_l/l$. The expected $\log h$ is at most $2(m+1)\log z$ since $\sum_{l\le z}(\log l)/l\le2\log z$. Hence at least half this Euler product remains after restricting to $h\le Q$. Montgomery's arithmetic large sieve gives the counting bound $O_{q,D}(e^{mH(T)}x/(\log x)^{1+m\rho})$, including the discarded $\sqrt x$ terms. Partial summation on $[L,T]$ gives (2). [Montgomery's inequality in Croot and Elsholtz, Theorem 1](https://ecroot.math.gatech.edu/gallagher.pdf), [Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Take $T$ first to be the largest odd prime divisor of $n$. The estimate (2) at $d=0$ and the lower bound $\eta$ give $H(T)\ge\rho\log\log L-C$ with a fixed nonnegative $C=C_{q,D}$. For large $L$, choose the first prime of $\mathcal B$ in the support at which the partial sum $H(T)$ reaches that threshold. Its overshoot is at most $1/L$. Applying (2) for each $0\le d<D$ at this same cutoff bounds each low-exponent sum by $O_{q,D}(1)$. The rest of $H(T)$ has exponents divisible by $2^D$. This proves (1).

Once the right hand side of (1) exceeds 1 one must have $k\ge L$. The members above $k$ have reciprocal sum at most 1, and those from $L$ through $k$ have reciprocal sum at most $\rho(\log\log k-\log\log L)+O_q(1)$ by Mertens' theorem in this progression. This gives $\log\log k\ge 2\log\log L-O_{q,D}(1)$ and the stated count bound.

The argument extends the earlier stopping argument for an ordinary least prime divisor by retaining just the chosen progression in the modulus sum at every stage. It is a written sieve proof. A bound for the binary exponent with even a single fixed exceptional prime remains open. [Earlier unlocalized argument](small_odd_prime_factors.md#many-odd-primes-have-exponents-divisible-by-a-prescribed-power-of-two)
