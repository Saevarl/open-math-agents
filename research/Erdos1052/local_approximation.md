# How closely deficient numbers can imitate a unitary perfect number

Let $\sigma^*(n)$ denote the sum of the unitary divisors of $n$. Given integers $B\ge3$, $E_0\ge2$, any positive modulus $M$ whose prime divisors are at most $B$, and $\varepsilon>0$, there exist arbitrarily large even integers $n$ with all the following properties.

- Every odd prime through $B$ divides $n$ to the same odd exponent $E\ge E_0$. Every other odd prime dividing $n$ occurs once.
- $2-\varepsilon<\sigma^*(n)/n<2$.
- In lowest terms $\sigma^*(n)/(2n)=u/q$, where $q$ is the largest prime factor of $n$, $q\nmid M$, and $u\equiv q\pmod M$. In particular $2n/q\mid\sigma^*(n)$, and the only prime where $\sigma^*(n)$ has a smaller valuation than $2n$ is $q$.

Choosing increasing cutoffs gives a sequence in which the exponent of every fixed prime tends to infinity, the reciprocal sum of the odd prime divisors diverges, and the even-exponent odd-prime reciprocal sum vanishes. The normalized ratio tends to 1 both over the reals and in every fixed $p$-adic field. Thus testing a fixed finite set of primes to arbitrary prescribed precision leaves a genuine obstruction at a moving prime. Sidney Graham constructed infinitely many real approximations in 1972, and Colin Defant studied the unrestricted real range. [Graham, *On “Almost Unitary Perfect” Numbers*, pp. 272–275](https://www.pme-math.org/journal/issues/PMEJ.Vol.5.No.6.pdf) [Defant, *Ranges of unitary divisor functions*](https://math.colgate.edu/~integers/s15/s15.pdf)

## Preparing the small prime powers

Let $P$ be the set of odd primes up to $B$. Choose $J$ with $2^J>B+1$ and take arbitrarily large $E\equiv1\pmod{\operatorname{lcm}_{l\in P}\varphi(l^J)}$. This makes $E$ odd. For distinct $p,l\in P$, Euler's theorem gives $p^E+1\equiv p+1\pmod{l^J}$. Since $p+1<l^J$, this fixes the valuation at $l$. When $p=l$, the valuation is zero. The total contribution at $l$ from these successors is the fixed integer
$$
 c_l=\sum_{p\in P}v_l(p+1).
$$
Take $E>\max_l c_l$ and large enough that $\prod_{p\in P}(1+p^{-E})$ lies below $2-2\eta$, where $0<\eta<\min(\varepsilon/3,1/8)$.

Now include sufficiently large simple primes $r>B$ with $r\equiv1\pmod{4\prod_{l\in P}l}$, until the product of the odd-component abundancies first exceeds $2-2\eta$. The sum of the reciprocals of the primes in this progression diverges, so a finite selection suffices. By taking the starting prime large, the product stays below $2-\eta$. No such $r+1$ is divisible by any $l\in P$. [Williams, Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

Let $m$ be the product of these odd components times $2^a$. Take $a$ a large positive multiple of all $l-1$ with $l\in P$. Then $2^a+1\equiv2\pmod l$, and $v_l(2m)=E>c_l=v_l(\sigma^*(m))$. At 2 the numerator valuation is fixed by the odd components, while $v_2(2m)=a+1$ can be taken arbitrarily large. Choose $a$ also large enough to keep $\sigma^*(m)/m<2$. Thus this ratio already lies in the required real interval. Every prime divisor of $M$ divides the denominator $d$ of the reduced fraction
$$
 \frac{\sigma^*(m)}{2m}=\frac{s}{d},\qquad 0<s<d.
$$

## Supplying the remaining denominator with one prime

Set $k=d-s$. Both $s$ and $k$ are coprime to $dM$ because $(s,d)=1$ and all prime divisors of $M$ divide $d$. Choose an arbitrarily large prime $q$ in the reduced residue class $kq\equiv s\pmod{dM}$ using Dirichlet's theorem. Then
$$
 s(q+1)\equiv dq\pmod{dM}.
$$
Consequently $u=s(q+1)/d$ is an integer satisfying $u\equiv q\pmod M$. For $q>s$ one has $0<u<q$, so $u/q$ is already reduced. This step is [proved in Lean](one_prime_completion.lean), including the existence of arbitrarily large primes in the required class.

Take $q$ larger than every component prime of $m$ and set $n=mq$. Multiplicativity gives $\sigma^*(n)/(2n)=u/q$. Its real value exceeds $\sigma^*(m)/(2m)$ and is strictly less than 1. All other assertions now follow. For the sequence take $B\to\infty$, $M=B!$, $E_0\to\infty$, $a\to\infty$, and $\varepsilon\to0$.

## An integer example

Take $m=2^{20}3^7\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29\cdot37$. Its reduced normalized abundancy is $168697535/169396656$. For $M=432$ one eligible prime is $q=341673055151$. With $n=mq$,
$$
 \frac{\sigma^*(n)}{2n}=\frac{340262928095}{341673055151}.
$$
The numerator and denominator are both 383 modulo 432, and $\sigma^*(n)/n>1.99$.
