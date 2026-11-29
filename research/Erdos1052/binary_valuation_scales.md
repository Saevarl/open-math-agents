# Where the binary valuation of a unitary perfect number is supplied

Let $n$ be unitary perfect and $a=v_2(n)$. For an odd prime divisor $p$, put $e_p=v_p(n)$, $w_p=v_2(p^{e_p}+1)$ and $W_n(x)=\sum_{2<p\mid n,\ p\le x}w_p$. The exact unitary identity gives $\sum_{2<p\mid n} w_p=a+1$. We study how much of that sum can come from primes below a growing cutoff.

* If every odd exponent is at most $E$, then $W_n(x)\ll_E x/(\log x)^2$ for $x\ge3$.
* Along any sequence with $a\to\infty$ and $v_l(n)=o(a)$ for each fixed odd prime $l$, for every fixed $D\ge1$, $C>0$ and $x=C a\log a$,
$$
 W_n(x)=\#\{2<p\mid n:p\le x,\ 2^D\mid e_p\}+o(a). \tag{3}
$$
* Conversely, a linear excess $W_n(x)-\pi(x)$ at this scale forces linear-size valuations at multiple bounded odd primes, as quantified below.

These distributional conclusions concern the share of the valuation at a given scale. For existence of a large prime alone, Stewart's Theorem 1.1 applied to $\Phi_{2a}(2,1)\mid2^a+1$ already gives a prime divisor exceeding $2a\exp(\log(2a)/(104\log\log(2a)))$ for sufficiently large $a$. [C. L. Stewart, *On divisors of Lucas and Lehmer numbers*](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf)

## The mean contribution over primes

Write $e_p=v_p(n)$ for odd $p\mid n$. The exact unitary identity gives
$$
 a+1=\sum_{p\mid n,\ p\text{ odd}}v_2(p^{e_p}+1).
$$
Odd $e_p$ give $v_2(p+1)$, since $(p^{e_p}+1)/(p+1)$ is odd. Even $e_p$ give 1. At a cutoff $x$, the partial sum is bounded by the sum of $v_2(p+1)$ over all odd primes through $x$.

In fact
$$
 \sum_{2<p\le x} v_2(p+1)\sim 2x/\log x .
$$
Expand the weight as $\sum_{j\ge1}\mathbf1_{p\equiv-1\bmod 2^j}$. For each fixed $j$ the prime number theorem in arithmetic progressions gives proportion $1/\varphi(2^j)$. For $2^j\le\sqrt x$ the Brun–Titchmarsh bound is $O(x/(\varphi(2^j)\log x))$ uniformly, so the normalized tail beyond any fixed $j$ is bounded by a geometric tail. Above $\sqrt x$ the elementary bound $x/2^j+1$ sums to $O(\sqrt x+\log x)$ since $2^j\le x+1$. Now $\sum_{j\ge1}1/\varphi(2^j)=2$. Consequently $W_n(x)\le(2+o(1))x/\log x$ uniformly in $n$. [Montgomery and Vaughan, *The large sieve*](https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED)

If $v_l(n)\le V$ for a fixed odd prime $l$, at most $V$ odd-exponent sources have $p\equiv-1\pmod l$, because each spends a factor of $l$ in $p^{e_p}+1$. In this progression the weight can be bounded by 1, apart from these sources at total cost $O(V\log x)$. The mean of the removed weight $v_2(p+1)-1$ on that progression, summed over all primes through $x$ and divided by $x/\log x$, tends to $1/(l-1)$. For any fixed $j\ge2$ this follows from the same prime number theorem and the Chinese remainder theorem at $2^j l$. The preceding geometric bound controls the tail. Hence $W_n(x)\le(2-1/(l-1)+o(1))x/\log x$ uniformly for the prescribed $l,V$.

## A uniform bound when the odd exponents are bounded

Choose $D$ with $2^D>E$. The [valuation sieve](valuation_sieve.md) bounds $H=\sum_{p\mid n,\ p\text{ odd}}1/p$ by a constant depending only on $E$. Split the odd prime divisors according to $d=v_2(e_p)<D$, and put $m=2^d$. If a prime $r\equiv1\pmod{2m}$ lies outside the support, a source $p$ in this class avoids all $m$ roots of $X^m=-1$ modulo $r$, since $p^m+1\mid p^{e_p}+1\mid2n$.

We count the sources in this class with $\sqrt x<p\le x$ and $2^j\mid p+1$, for $j\ge1$ with $2^j\le\sqrt x$. Parameterize $p=2^j u-1$ and put $T=x/2^j$. At each odd modulus prime $r$ the map $u\mapsto 2^j u-1$ is bijective, independently of $j$. Sieve the interval $1\le u\le T+1$ through $z=\lfloor\sqrt T\rfloor^{1/(8(m+1))}$. All sources avoid zero for $p$ modulo these primes because $p>\sqrt x$. Before exceptions one has $\nu_r=1+m\mathbf 1_{r\equiv1\bmod{2m}}$ forbidden classes for $r>2(m+1)$. The Euler product $\prod_{r\le z}(1-\nu_r/r)^{-1}$ is $\gg_m(\log z)^2$ by Mertens in progressions, since the relevant progression has density $1/\varphi(2m)=1/m$. Removing the extra roots for support primes loses at most $\exp(mH+O_m(1))$. The same squarefree-weight expectation argument as in the valuation sieve bounds the large-sieve count by
$$
 \ll_E T/(\log T)^2 \ll_E x/(2^j(\log x)^2).
$$
The constants are independent of $j$.

Sum geometrically over these $j$ and over the $D$ exponent classes. For $2^j>\sqrt x$ use $x/2^j+1$ again. The small primes $p\le\sqrt x$ have total weight $O(\sqrt x\log x)$. This proves the uniform estimate
$$
 \sum_{p\mid n,\ 2<p\le x} v_2(p+1)\ll_E x/(\log x)^2 .
$$
Thus the primes up to any $x=o(a(\log a)^2)$ contribute $o(a)$ to the binary valuation as $a\to\infty$ (for $x<\sqrt a$ the conclusion is immediate). The proof requires only a uniform $H$ and a uniform upper bound on $v_2(e_p)$, so it allows unbounded odd parts of the exponents whenever these two conditions hold.

## Bounded contributions from shallow exponent classes

Fix a shallow class $d<D$ and $m=2^d$. Choose any finite set $W$ of odd primes $l\equiv1\pmod{2m}$. Apart from at most $\sum_{l\in W}v_l(n)=o_W(a)$ source primes, all sources of this class avoid the $m$ roots of $X^m=-1$ modulo every $l\in W$. Indeed, a source hitting a root spends a factor of $l$ in the exact successor product. On the reduced residue classes modulo $\prod_{l\in W}l$, the surviving proportion is
$$
 \beta_W=\prod_{l\in W}\left(1-\frac m{l-1}\right).
$$
The finitely many primes dividing the modulus can be added to the exceptions. For the nonexceptional sources we bound $v_2(p^{e_p}+1)$ by $v_2(p+1)$. Among **all** primes in the surviving classes up to $x$, the sum of this latter weight is asymptotic to $2\beta_W x/\log x$ whenever $\beta_W>0$. The proof is the fixed-$j$ prime number theorem and geometric tail estimate above, using the Chinese remainder theorem because $\prod_{l\in W}l$ is odd. At $x=C a\log a$, the exceptions also have total weight $o(a)$. For any fixed $J$, their first $J$ binary levels cost $J\,o_W(a)$, and all higher levels, even over all primes through $x$, cost $O(2^{-J}x/\log x)+o(x/\log x)$ by the geometric tail above. Take the upper limit and then let $J$ grow.

The reciprocal sum of primes $l\equiv1\pmod{2m}$ diverges, so $\beta_W$ can be made arbitrarily small before taking $x\to\infty$. Thus the whole shallow-class contribution is $o(a)$, using $x/\log x=O(a)$. Sum over the fixed $D$ shallow classes. Below the cutoff every remaining exponent is even, so each contributes exactly one binary unit. The primes above the cutoff retain their exact contribution. The proof only needs a divergent reciprocal sum of primes with sublinear valuations in each of the displayed progressions. [Williams, Mertens' theorem in progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

There is an exact divisibility associated with the deep exponents. For $D\ge1$ let $T_D$ be the deep odd prime divisors $p$ with $2^D\mid e_p$. Then
$$
 \prod_{p\in T_D}\frac{p^{e_p}+1}{2}
 \ \bigm|\ \prod_{q\mid n,\ q\equiv1\bmod{2^{D+1}}}q^{e_q}. \tag{4}
$$
The factors on the left are odd because $e_p$ is even. If an odd prime $q$ divides such a successor, write $e_p=2^D b$. The order of $p^b$ modulo $q$ is exactly $2^{D+1}$, so $q\equiv1\pmod{2^{D+1}}$. The full successor product is $2n$ and hence supplies the indicated multiplicity bound. The exact divisibility (4), for any subset of those odd primes, is [proved in Lean](successor_chains.lean) as `deep_odd_parts_dvd`.


For example suppose (3) holds and $W_n(x)\ge\eta a$ at $x=C a\log a$ along a sequence, with $\eta>0$ fixed. Use only $T=\{p\in T_D:p\le x\}$ on the left of (4). Let $R_D$ consist of all odd prime divisors of $n$ that are 1 modulo $2^{D+1}$. Dropping the positive log increments and cancelling the contributions of $R_D\cap T$ gives
$$
 \sum_{q\in R_D\setminus T} e_q\log q
 \ge \sum_{p\in T\setminus R_D}e_p\log p-\#T\log2. \tag{6}
$$
There are at least $(\eta-o(1))a$ members of $T$ by (3), while $\#(R_D\cap[2,x])\le (C/2^D+o(1))a$ by the prime number theorem at this fixed modulus. For $2^D>C/\eta$, taking a factorial lower bound for the product of the distinct primes in $T\setminus R_D$ shows that the lower limit of (6), divided by $a\log a$, is at least $2^D\eta-C$ on its right. The receiving primes are either above $x$ or have $v_2(e_q)<D$. There are only $o(a)$ shallow sources below $x$, by the proof of (3). If their odd exponent parts are uniformly bounded, their contribution to the left is $o(a\log a)$ for this fixed $D$. Thus for any fixed $h\ge1$ the quantity
$$
 (a\log a)^{-1}\sum_{q\mid n,\ q>x,\ q\equiv1\bmod{2^h}} e_q\log q
$$
tends to infinity, by first choosing arbitrary $D\ge h$ with $2^D>C/\eta$, then taking a lower limit. This expresses a transfer from many moderate-size prime divisors to large prime divisors in progressions of arbitrarily small fixed density, conditional on the specified share of binary valuation.

## A concentration that forces small primes to high exponents

Without any hypothesis on odd exponents, fix $0<\delta<1$ and suppose that for a cutoff $x\le C a\log a$ at least $\pi(x)+\delta a$ of the binary valuation comes from primes through $x$, where $C>0$ is fixed. Then a linear-size valuation must occur at a small odd prime. More precisely, choose **any** set $\mathcal L$ of odd primes whose reciprocals have divergent sum and any fixed integer $k\ge1$. There exist $L_{\delta,k,C,\mathcal L}$ and $c_{\delta,k,C,\mathcal L}>0$ such that at least $k$ distinct $l\in\mathcal L$ below this cutoff satisfy
$$
 v_l(n)\ge c_{\delta,k,C,\mathcal L}\,a. \tag{8}
$$

Even granting one binary unit for every prime through $x$, at least $\delta a$ extra units must come from odd-exponent sources below this cutoff. Choose a fixed $J$ large enough in terms of $C,\delta$ that the geometric tail at levels $j>J$ is at most $\delta a/4$ for large $a$. There must be at least $b_\delta a$ distinct odd-exponent sources, for example with $b_\delta=\delta/(4J)$. For any finite subset $W$ of $\mathcal L$, the primes through $x$ avoiding $-1$ modulo every $l\in W$ have count $(\prod_{l\in W}(1-1/(l-1))+o_W(1))x/\log x$, with a bounded exception for the primes in $W$. Choose $k$ disjoint finite groups $W$ with each product below $b_\delta/(4(C+1))$. For every group, at least $b_\delta a/2$ of the odd-exponent sources must supply some $l\in W$ through their successor. Thus $\sum_{l\in W}v_l(n)\ge b_\delta a/2$. Taking one prime from each group proves (8), with a positive constant obtained by dividing by twice the largest group size. The threshold on $a$ may depend on all the fixed groups.

## Large prime factors contributed by individual sources

In the situation of (8), each of the $k$ distinct bounded source primes $l$ with $e_l\ge c a$ has an odd prime divisor of $l^{e_l}+1$ exceeding every fixed multiple of $a(\log a)^B$ for large $a$, for every fixed $B$. This follows from Stewart's Theorem 1.1 at index $2e_l$. This counts distinct sources. The large receiving prime may occur for several sources.

There is a general version retaining multiplicities. Define $f(d)=2d\exp(\log(2d)/(104\log\log(2d)))$ for sufficiently large $d$. For an integer threshold $t$ above an absolute constant and any $b\ge1$,
$$
 \sum_{p\mid n}\#\{d\mid e_p:e_p/d\text{ odd},\ d\ge t,\ b\mid 2d\}
 \ \le\sum_{q\mid n,\ q>f(t),\ q\equiv1\bmod b}e_q. \tag{9}
$$
Include $p=2$ with $e_2=a$ on the left. Indeed $p^{e_p}+1$ is the product of $\Phi_{2d}(p,1)$ over the divisors $d$ with odd quotient. For each selected factor Stewart supplies a prime $q>f(d)\ge f(t)$. His threshold depends only on $\omega(p)$ and the discriminant of $\mathbb Q(p)$, hence is uniform over prime bases. This $q>2d$ does not divide the cyclotomic index, so the order of $p$ modulo $q$ equals $2d$. Thus $q\equiv1\pmod b$. The product of the chosen primes with multiplicity divides the full product of successors $2n$. This gives (9). The same argument gives a weighted bound with $\log f(d)$ per selected divisor on the left and $e_q\log q$ on the right. [Stewart, Theorem 1.1 and the primitive-divisor criterion](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/s11511-013-0105-y.pdf)

## A polynomial lower bound on every fixed valuation

Suppose at least $\eta a$ of the binary valuation is supplied by odd-exponent sources through $x=C a\log a$, for fixed $C,\eta>0$, and that $H_1=\sum_{2<p\mid n,\ 2\mid e_p}1/p\le H_*$ uniformly. Then for **every** fixed odd prime $l$ there is $c=c(C,\eta,H_*,l)>0$ such that $v_l(n)\ge a^c$ for all sufficiently large $a$ in the family. The threshold and the exponent may depend on $l$.

Indeed the high binary levels beyond a sufficiently large fixed $J$ cost less than $\eta a/2$ by the Brun–Titchmarsh tail. Thus at least $\eta a/(2J)$ distinct odd-exponent source primes lie below $x$. Use the $D=1$ sieve with $\rho=1/(l-1)$. The crucial saving is that the at most $v_l(n)$ exceptional primes in $-1\bmod l$ have total reciprocal mass at most $\rho\log\log(3+v_l(n))+O_l(1)$, because they lie in that same progression. The [counting bound before partial summation](valuation_sieve.md#sieving-each-remaining-exponent-class) gives
$$
 a\ll e^{H_*}\bigl(\log(3+v_l(n))\bigr)^\rho
 \frac{x}{(\log x)^{1+\rho}}.
$$
Substitute $x=C a\log a$ to get $\log(3+v_l(n))\gg\log a$ and reduce the exponent slightly to absorb the additive 3. These bounds cover all fixed primes simultaneously in the sense of their individual eventual statements. They do not assert a common threshold for infinitely many primes.
