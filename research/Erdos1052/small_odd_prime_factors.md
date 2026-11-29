# Small odd prime divisors of a unitary perfect number

Let $n$ be unitary perfect, let $a=v_2(n)$, and list its distinct odd prime divisors in increasing order as $p_1,\ldots,p_k$. For every fixed $j\ge1$ there are constants $C_j,B_j>0$ such that whenever $k\ge j$,
$$
 p_j\le C_j(\log(3+a))^{B_j}.
$$
More precisely, for an arbitrary exceptional set $F$ of at most $j-1$ odd prime divisors, put $L=\min\{p\mid n:p\text{ odd},\ p\notin F\}$. If $h$ counts the odd primes outside $F$ of exponent exactly one, then
$$
 \log(3+h)\ \ge\ c_j L^{b_j}\log L
$$
for all sufficiently large $L$, where $c_j,b_j>0$. The constants are uniform even when the exceptional primes change with $n$. Taking $F$ to consist of the $j-1$ smallest odd prime factors gives the first assertion since $h\le k\le a+1$. The last inequality follows by taking the 2-adic valuation of the unitary balance. In particular $p_j\ll_j(\log\log(3n))^{B_j}$.

## A gap in the contribution from a bounded number of odd components

Write $p^{e_p}\parallel n$. The set $K=\{1\}\cup\{1+1/q:q\ge3\text{ odd}\}$ is compact. The products of $j-1$ elements of $K$ form a compact set missing 2. For a product with at least two factors other than 1, its numerator is divisible by 4 while twice its denominator is 2 modulo 4. Products with at most one such factor are at most $4/3$. This includes the empty product when $j=1$.

The product over all odd components is $2/(1+2^{-a})$. The product over $F$ belongs to that compact set and is less than 2. There is therefore $\delta_j>0$ such that, for sufficiently large $a$, the sum of $\log(1+p^{-e_p})$ outside $F$ is at least $2\delta_j$. For bounded $a$ there are only finitely many unitary perfect numbers, so they can be omitted for all sufficiently large $L$. All exponents at least two outside $F$ contribute at most $\sum_{t\ge L}t^{-2}$. For large $L$ we obtain
$$
 \sum_{p\notin F,\ e_p=1}\frac1p\ge\delta_j. \tag{1}
$$
All sums indexed by $e_p$ here range over odd prime divisors of $n$. [Subbarao and Warren, product formula and Theorem 3](https://doi.org/10.4153/CMB-1966-018-4)

## Sieve for the primes occurring to the first power

Let $N(x)$ count the primes in (1) up to $x$, for $x\ge L$. The bound
$$
 N(x)\ll_j \frac{x}{\log x\log L} \tag{2}
$$
is uniform in $n,F,L,x$. Here is a direct proof. Sieve only the counted primes $p$ in $(\sqrt{x},x]$, and use prime moduli $l\le\sqrt{x}$. Every such $p$ avoids zero modulo $l$. For an odd prime $l<L$ outside $F$ it also avoids $-1$ modulo $l$. Indeed, $p+1\mid 2n$, whereas $l\nmid 2n$. Thus at every odd modulus prime one may use
$$
 \nu_l=1+\mathbf 1_{l<L,\ l\notin F}
$$
for the number of excluded classes. Ignore the modulus prime 2.

For $Q=\lfloor\sqrt x\rfloor$, the denominator in Montgomery's arithmetic large sieve is
$$
 G(Q)=\sum_{d\le Q,\ d\ {\rm odd\ squarefree}}\prod_{l\mid d}\frac{\nu_l}{l-\nu_l}.
$$
Put $z=Q^{1/16}$. The total weight of squarefree products of odd primes up to $z$ without the cutoff on $d$ equals $W=\prod_{3\le l\le z}(1-\nu_l/l)^{-1}$, with the product indexed by primes. Under the corresponding normalized weights, each $l$ is included with probability $\nu_l/l$. Hence the expected $\log d$ is at most $4\log z$, using $\sum_{l\le z}(\log l)/l\le2\log z$. The latter estimate follows by bounding $\sum_{l\le z}\lfloor z/l\rfloor\log l$ by $\log(\lfloor z\rfloor!)$. Markov's inequality gives $G(Q)\ge W/2$.

By the prime harmonic sum estimate,
$$
 \log W\ge \sum_{3\le l\le z}\frac1l+
             \sum_{3\le l\le z,\ l<L,\ l\notin F}\frac1l
 \ge \log\log z+\log\log(\min(z,L))-O_j(1).
$$
Since $x\ge L$ and $z$ is a fixed positive power of $Q$, this gives $G(Q)\gg_j\log x\log L$ for large $L$. Montgomery's inequality bounds the sifted count by $(x+Q^2)/G(Q)$. The omitted primes at most $\sqrt{x}$ contribute at most $\sqrt{x}\ll x/(\log x)^2$. This proves (2). [Croot and Elsholtz, Theorem 1](https://ecroot.math.gatech.edu/gallagher.pdf) [Williams, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

## Converting the sieve into a bound for the prime divisor

By (1), $h\ge\delta_j L$. Set $X=2h/\delta_j\ge L$. The reciprocal sum over primes greater than $X$ is at most $h/X=\delta_j/2$. On $[L,X]$, partial summation in (2) gives
$$
 \frac{\delta_j}{2}
 \le \frac{N(X)}{X}+\int_L^X\frac{N(t)}{t^2}\,dt
 \ll_j \frac{1+\log(\log X/\log L)}{\log L}.
$$
Consequently $\log X\ge c_j L^{b_j}\log L$ for some positive constants $c_j,b_j$. The same holds for $\log(3+h)$ on adjusting constants. This proves the claims.

## Many odd primes have exponents divisible by a prescribed power of two

The same sieve also strengthens the reciprocal bound in the [preceding argument](large_least_odd_prime.md). For each fixed $D\ge1$,
$$
 \sum_{p\notin F,\ 2^D\mid e_p}\frac1p
 \ge 2^{1-D}\log\log L-O_{j,D}(1). \tag{3}
$$
Consequently the number $r_D$ of primes in this sum satisfies $\log r_D\gg_{j,D}(\log L)^{1+2^{1-D}}$ for sufficiently large $L$.

To prove (3), fix $d\ge0$, write $m=2^d$ and put $H_T=\sum_{p\notin F,\ p\le T,\ p\mid n}1/p$, where only odd primes are counted. For the primes with $v_2(e_p)=d$, we have $p^m+1\mid 2n$. For every odd prime $l\equiv1\pmod{2m}$ outside the support of $n$, this excludes all $m$ roots of $X^m=-1$ modulo $l$. For $L\le x\le T$, again sieve only $p\in(\sqrt{x},x]$. We may retain the zero restriction at *every* prime $l\le\sqrt{x}$, including those dividing $n$.

Discard $l\le 2(m+1)$ and the primes of $F$. Start with $\nu_l=1+m\mathbf 1_{l\equiv1\bmod 2m}$ at the remaining primes. At a prime in the support of $n$, replace $\nu_l$ by 1. The Euler product up to $z=Q^{1/(8(m+1))}$ before replacement is $\gg_{j,m}(\log z)^2$ by Mertens' theorem in the progression $1\bmod 2m$, since $\varphi(2m)=m$. Removing the at most $j-1$ prime moduli of $F$ costs a bounded factor uniformly in $F$. For a replaced modulus in the indicated progression, the logarithmic loss is
$$
 \log\frac{l-1}{l-m-1}=\frac m l+O_m(l^{-2}).
$$
The loss at other replaced moduli is zero. Since $z\le T$, the logarithmic loss is at most $mH_T+O_m(1)$. With the same expectation argument, using $\mathbb E\log d'\le2(m+1)\log z$ for the squarefree product $d'$, the sieve denominator is $\gg_{j,m} (\log x)^2\exp(-mH_T)$. Adding the discarded $p\le\sqrt{x}$ to the count, then using partial summation through $T$, gives
$$
 \sum_{p\notin F,\ p\le T,\ v_2(e_p)=d}\frac1p
 \ll_{j,m} \frac{\exp(mH_T)}{\log L}. \tag{4}
$$

With $T$ the largest odd prime outside $F$, inequality (1) and (4) for $m=1$ imply $H_T\ge\log\log L-C_j$. Now put $M=2^{D-1}$ and choose the first prime at which $H_T$ reaches $(\log\log L-C_j)/M$, for large $L$ and $C_j\ge0$. The overshoot is at most $1/L$. Formula (4) bounds the sum for each of the $D$ classes $0\le d<D$ up to this $T$ by $O_{j,D}(1)$. All remaining primes in this partial sum have $2^D\mid e_p$, proving (3).

For large $L$, (3) gives $r_D\ge L$. The reciprocal sum over its members above $r_D$ is at most 1, and the sum from $L$ to $r_D$ is at most $\log\log r_D-\log\log L+O(1)$ by Mertens' theorem. The stated bound on $r_D$ follows.

The argument bounds small prime divisors in terms of the binary exponent. It leaves open whether the binary exponent is uniformly bounded. The compactness and parity argument for the uniform gap is kernel-checked in [the accompanying Lean file](odd_component_gap.lean), theorem `OMA.OddComponentGap.uniform_odd_product_gap`. The sieve estimates and the resulting prime bounds are written proofs.

## Uniform control of abundancy in the tail

Let $H_R=\sum_{p\mid n,\ p\text{ odd},\ e_p\ge2}1/p$. For every unitary perfect $n$ and every real $x\ge3$, with an absolute constant,
$$
 \sum_{p>x,\ e_p=1}\frac1p\ll \frac{\exp(H_R)}{\log x}. \tag{5}
$$
There is no restriction on the small prime divisors here. Indeed, the total reciprocal sum for odd exponent-one primes is at most $2\log 2$, because $1/p\le2\log(1+1/p)$ and the total unitary abundancy is 2. To count exponent-one primes through $t$, sieve the interval $(\sqrt t,t]$ as before. At each prime $l\ge5$ use two forbidden classes, zero and minus one, except that only zero is forbidden if $l\mid n$. In the Euler product up to $z=\lfloor\sqrt t\rfloor^{1/16}$, the total logarithmic loss from these replacements is at most
$$
 \sum_{l\mid n,\ l\ge5}\log\frac{l-1}{l-2}
 \le H_R+2\log 2+O(1).
$$
The denominator and expectation argument used above gives $N_1(t)\ll \exp(H_R)t/(\log t)^2$, now counting all odd exponent-one primes. The $\sqrt t$ discarded elements are absorbed in this bound. Partial summation to infinity gives (5).

In particular, the least odd prime $L_1$ occurring to the first power satisfies $\log L_1\ll\exp(H_R)$. To see existence and the required positive lower bound, the log of the odd abundancy is at least $\log(4/3)$ since $n$ is even, while the contribution of all repeated odd components is at most
$$
 \sum_{k\ge1}\frac1{(2k+1)^2}
 \le\frac14\sum_{k\ge1}\frac1{k(k+1)}=\frac14.
$$
Thus the exponent-one reciprocal sum is at least $\log(4/3)-1/4>0$. Apply (5) at $L_1-1$ for $L_1\ge5$. The case $L_1=3$ is covered by enlarging the constant.

There is also a restriction on any infinite sequence of distinct unitary perfect numbers with $H_R\le K$. Pass to a diagonal subsequence on which each odd prime is always absent eventually, has a fixed positive exponent eventually, or has exponent tending to infinity. Write $e(p)$ for the exponent in the second case. Then
$$
 \prod_{p\text{ with fixed positive }e(p)} (1+p^{-e(p)})=2.
$$
In fact, (5) controls the exponent-one part of the logarithmic tail uniformly by $O(e^K/\log x)$, and the repeated part is at most $\sum_{t>x}t^{-2}$. The binary exponents tend to infinity by fixed-exponent finiteness. Passing first to the subsequence limit in each finite product and then letting $x$ grow proves the identity. Infinitely many odd primes must have fixed positive exponents on this subsequence, by the parity argument excluding 2 from every finite such product. Whether such an infinite support can occur remains open.
