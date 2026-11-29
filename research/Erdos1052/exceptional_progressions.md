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

## A common interval fills up in every reduced residue class

Neon suggested retaining the two simultaneous sieve bounds and integrating their lower envelope. Its integral has a linear dependence on the reciprocal mass above the cutoff. This also gives the following stronger conclusion using the fixed-modulus sieve only. It applies to all three choices of $L$ above.

For large $L$ there is a single $z\ge\exp(L^c)$, with $z\le C(a+1)$ for absolute $c,C>0$, such that for every fixed $D\ge1$ and every fixed reduced residue class $b\pmod q$,
$$
 \sum_{\substack{L\le p\le z,\ p\mid n,\ p\equiv b\pmod q\\2^D\mid e_p}}\frac1p
 =\left(\frac1{\varphi(q)}+o_{q,D}(1)\right)
   \log\frac{\log z}{\log L},
 \qquad \log\frac{\log z}{\log L}\gg \log L . \tag{3}
$$
Here the limit is as $L\to\infty$. There is no restriction on $b$ modulo powers of two. In particular the lower bound for the deep-exponent mass in any fixed reduced class grows at least as a constant times $\log L$.

To see the integral behind this strengthening, consider the simple primes above any cutoff $X\ge3$, and write $A,B$ for the reciprocal sums of repeated odd primes through $X$ and above $X$. By the same sieve as above for $d=0$, at $t\ge X$ their count is at most
$$
 C e^A \frac{t}{\log t}
 \min\left(\frac1{\log X},\frac{e^B}{\log t}\right).
$$
For the first bound, use the extra residue $-1$ only at missing modulus primes through $\min(X,\lfloor\sqrt t\rfloor^{1/16})$. For the second use every missing modulus through the sieve limit. The global simple-prime reciprocal sum is bounded by $2\log2$, absorbing those support losses in the constant. The discarded primes through $\sqrt t$ are absorbed in both estimates. Integrating the two pieces at $t=X^{e^B}$ bounds the simple-prime reciprocal sum above $X$ by $Ce^A(1+B)/\log X$. At the cutoffs in this note $A$ stays bounded. The simple tail is bounded below, so $B\gg\log L$ at $X=L-1$.

For the common-interval assertion keep track of the missing primes throughout the integration. For $t=L^{e^s}$ define $z(t)=\lfloor\sqrt t\rfloor^{1/16}$ and $g(s)=\sum_{L\le l\le z(t),\ l\nmid n}1/l$ over primes. When $z(t)<L$ take this sum to be zero. Using the extra residues below $L$ and at the missing primes from $L$ through $z(t)$ gives the count
$$
 N(t):=\#\{p\in[L,t]: e_p=1\}
 \ll \frac{t\,e^{-g(s)}}{\log t\log L}.
$$
The discarded $\sqrt t$ terms fit since $e^{g(s)}\ll\max(1,\log t/\log L)$ by Mertens' estimate. There are at most $a+1$ odd prime divisors by valuation at 2. At $T=2(a+1)/\eta$ the primes above $T$ contribute at most $\eta/2$. Partial summation through $T$, including its endpoint term $N(T)/T=O(1/\log^2 L)$, now gives
$$
 \int_0^{\log(\log T/\log L)} e^{-g(s)}\,ds\ge c_0\log L
$$
for an absolute $c_0>0$. Put $h=c_0\log L/3$. Some $s\ge h$ satisfies $g(s)\le 2\log(s/h)$. Otherwise the integral would be at most $h+\int_h^\infty(h/s)^2ds=2h$. At that $s$ choose $z=z(t)$. Then $\log(\log z/\log L)=s+O(1)$ and $g(s)=o(s)$ uniformly, since $\log(s/h)/s=O(1/h)$. Hence the missing prime divisors cost only $o(s)$ in the whole interval. Mertens in any one fixed reduced class gives total prime reciprocal mass $s/\varphi(q)+O_q(1)$ on that interval.

It remains to remove the shallow exponents. For each fixed $d<D$, choose the extra $2^d$ forbidden residues at missing primes $l<L$ with $l\equiv1\pmod {2^{d+1}}$. Their density is $1/2^d$ and the total support mass below $L$ is bounded, so the sieve gives the count $O_d(t/(\log t\log L))$ uniformly for $t\ge L$. Partial summation up to $z$ costs $O_D((1+s)/\log L)=o_D(s)$ across all $D$ shallow classes combined. Subtracting these and the missing primes proves (3). The size of $z$ follows from $s\ge h$ and $t\le T$. This argument controls harmonic mass. The valuation identity for the successors of these deep prime powers remains a further constraint on any genuine solution. [Published large-sieve inequality](https://ecroot.math.gatech.edu/gallagher.pdf), [Mertens in arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)
