# Squarefree divisors of the binary exponent force excess

Let $n$ be unitary perfect with odd $a=v_2(n)$ and excess product $C$. Write $k=\omega(a)$, the number of distinct prime factors of $a$, and let $\Omega(C)$ count prime factors with multiplicity. Then
$$
                 2^k \le 1+2k+2\Omega(C).
$$
The number of distinct prime factors of an odd binary exponent is therefore bounded in terms of the excess, even when the primes themselves, their multiplicities in $a$, and the rest of the support of $n$ are unrestricted. For almost every odd exponent $a$ up to $X$, any solution at that exponent must satisfy $\log C\ge(\log X)^{\log 2-\epsilon}$ for every fixed $\epsilon>0$ once $X$ is sufficiently large. These assertions are written proofs. [Excess and successor identity](raised_forest.md)

## Counting prime factors three modulo four

Put $B_h=2^h+1$ and $B=B_a$. Let $M$ consist of the primes $p\equiv3\pmod4$ with $v_p(B)$ odd, and let $E$ consist of the primes $p\equiv3\pmod4$ dividing $\gcd(a,B)$. Every squarefree divisor $d$ of $a$, including one, contributes to the count
$$
                   2^{\omega(a)} \le |M|+2|E|.
$$
This inequality holds for every positive odd $a$, without a perfection assumption.

For $p\mid B$ let $m_p$ be half of the multiplicative order of two modulo $p$. Then $m_p\mid a$, $p\nmid m_p$, and for $h\mid a$ one has $p\mid B_h$ exactly when $m_p\mid h$. When this happens, lifting the exponent gives $v_p(B_h)=v_p(B)-v_p(a)+v_p(h)$. [Lifting formula](coprime_seed.lean)

For a fixed squarefree $d\mid a$, sum the parity of the number of prime factors three modulo four of $B_h$, counted with multiplicity, over $h\mid d$. The sum is odd because $B_1=3$ whereas $B_h\equiv1\pmod4$ at every other $h$. For each prime $p\equiv3\pmod4$ in $B$, the number of $h\mid d$ divisible by $m_p$ is odd exactly when $m_p=d$. Indeed when $m_p\mid d$ it equals $2^{\omega(d/m_p)}$. In the term with $v_p(h)$ the number of contributing $h$ is odd exactly when $m_p p=d$, since $d$ is squarefree and $p\nmid m_p$. Consequently
$$
 1\equiv \#\{p\in M:m_p=d\}
   +\sum_{p\in E:m_p=d}v_p(a)
   +\#\{p\in E:m_p p=d\} \pmod2 .
$$
Every squarefree $d$ must occur at one of these positions. A prime in $M$ gives at most one position, and a prime in $E$ at most two. This proves the bound. The sharper error term is the sum of $1+[v_p(a)\text{ odd}]$ over $p\in E$ with squarefree $m_p$.

## Paying for these primes in the successor product

Write $n=2^a BQ$, and put $J=\{p:p\mid C\}$ and $J_-=\{r\in J:r\equiv2\pmod3\}$. Write $e_p=v_p(n)$. Every $p\in M$ is three modulo eight. Indeed $2^a=-1\bmod p$ with $a$ odd, so $-2$ is a square modulo $p$. This excludes seven modulo eight by the supplementary laws of quadratic reciprocity. [Lean seed exclusion](seed_primes.lean)

Set aside $p=3$, which accounts for at most one mark. If $p\in M$ has even full exponent, its increment $v_p(C)$ is odd. This accounts for at most one mark per such raised seed. For every other $p\in M$ the exponent $e_p$ is odd, and $p^{e_p}+1$ has binary valuation exactly two.

* If $p\equiv2\pmod3$, its successor supplies a three.
* If $p\equiv1\pmod3$, the odd integer $(p^{e_p}+1)/4$ is two modulo three. Choose an odd prime $r\equiv2\pmod3$ in it. If $r$ is raised, use one occurrence of $r$ in $Q$. Otherwise $r$ is an unraised nonseed, occurs only once in the entire odd successor product and has full exponent one. Its own successor supplies a three.

The threes in the first case come from seeds. Those in the second case come from simple nonseeds and are distinct for distinct chosen unraised targets. Thus altogether at most $v_3(Q)=v_3(C)$ marks use a three. This yields the more precise inequality
$$
 2^k\le 2|E|+[3\in M]+v_3(C)
     +\#\{p\in M\setminus\{3\}:v_p(C)\text{ odd}\}
     +\sum_{r\in J_-}v_r(Q).
$$
For a raised seed $r$ one has $v_r(Q)=v_r(C)$. For a raised nonseed one has $v_r(Q)=v_r(C)+1$, and such a prime cannot occur in the marked seed term. The three terms on the right involving $C$ or $Q$ therefore cost at most $2\Omega(C)$ together. Since $|E|\le k$, the stated uniform bound follows.

If $C$ has only prime factors one modulo three, then $v_3(C)=0$ and $J_-$ is empty. In that case the stronger bound $2^k\le2|E|+1+\omega(C)$ holds, with distinct raised primes replacing their multiplicities.

For the assertion about density, truncate the count of odd prime divisors of $a$ at $X^{1/4}$. Its mean over odd integers up to $X$ is $\log\log X+O(1)$ and its variance is $O(\log\log X)$ by the prime reciprocal sum and the elementary pairwise divisibility calculation. Chebyshev's inequality gives $k\ge(1-\delta)\log\log X$ outside $o(X)$ exponents for any fixed $\delta>0$. Use the uniform bound and $\log C\ge\Omega(C)\log 3$, taking $\delta$ sufficiently small relative to $\epsilon$. The exceptional set is measured among all odd exponents, regardless of whether they support solutions. [Second-moment argument](odd_exponent_forest.md) [Prime reciprocal estimates](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

## Odd exponents at odd prime bases

The odd successor identity also bounds the exponents of sources two modulo three. Let $D$ be the set of odd primes $s\mid n$ with $s\equiv2\pmod3$ and $e_s$ odd. For any positive integer $m$, let $W(m)$ count its odd prime factors two modulo three, with multiplicity. For any binary exponent, odd or even, one has
$$
 \sum_{s\in D}\bigl(W(e_s)+W(s+1)+v_3(e_s)+v_3(s+1)-1\bigr)
       +\#\{s\in D:s\mid B\}
 \le v_3(Q)+\sum_{r\in J_-}v_r(Q).
$$
For each odd prime power $q^j\mid e_s$ with $q\equiv2\pmod3$ the quotient $(A^q+1)/(A+1)$ at $A=s^{q^{j-1}}$ is odd and two modulo three. It is the cyclotomic factor $\Phi_{2q^j}(s)$. Together with $s+1$, these factors divide $s^{e_s}+1$ as a product because $e_s$ is odd and their cyclotomic indices are distinct. This counts at least $W(e_s)+W(s+1)$ occurrences of negative-residue odd primes. Summing over sources, each occurrence consumes either one unit of raised capacity from $J_-$ or the unique occurrence of an unraised simple nonseed $r\equiv2\pmod3$. All the latter $r$ belong to $D$ and each supplies a three. They are disjoint from $s\in D$ dividing $B$, which also supply a three. Finally each $s\in D$ supplies exactly $v_3(s+1)+v_3(e_s)$ threes by lifting. After its first three, the remaining occurrences pay for the two valuation terms minus one. This proves the inequality without any bound on the number of odd components or on their exponents.

## Primitive targets with a bounded return valuation

Let $s$ be any prime component base in $n$. Write $e_s=h u$ with $h$ a power of two and $u$ odd. At least $2^{\omega(u)}-1-\omega(u)$ distinct odd target primes $p\mid s^{e_s}+1$ satisfy both
$$
 \operatorname{ord}_p(s)=2hd\quad\text{for distinct squarefree }d\mid u,
 \qquad v_s(p^{s-1}-1)\le h.
$$
In particular for odd $s$, a target in this set returning a factor of $s$ contributes at most $h+v_s(e_p)$ occurrences to the return. This combines a lower bound for the number of targets with an upper bound for their individual return valuations.

Put $x=s^h$. For each squarefree $d>1$ dividing $u$, take $U_d=\Phi_{2d}(x)$. The factorization of $1+X^d$ over its odd divisors gives, by Möbius inversion,
$$
 \Phi_{2d}(X)=\prod_{j\mid d}(1+X^j)^{\mu(d/j)}
              \equiv1+\mu(d)X\pmod{X^2}
$$
in the power series ring at zero. Hence $U_d^{s-1}\not\equiv1\pmod{s^{h+1}}$, since $\mu(d)=\pm1$. Some prime $p\mid U_d$ must have $p^{s-1}\not\equiv1\pmod{s^{h+1}}$. This $p$ is odd. If $x$ is even the factor has odd value. If $x$ is odd, all $x^j+1$ in the product have the same binary valuation for odd $j$, so $v_2(U_d)=0$.

For this $p$, write $m=\operatorname{ord}_p(x)/2$, an odd divisor of $d$. If $m<d$, the valuation of $p$ in $U_d$ is the Möbius sum of the valuations of $x^j+1$ over $j\mid d$ divisible by $m$. By lifting, those valuations are $v_p(x^m+1)+v_p(j/m)$. The constant term cancels. Because $d/m$ is squarefree, the remaining sum vanishes unless $d/m=p$, in which case it is one. For example, this follows by summing the indicator $[p\mid j/m]$ with its Möbius coefficient over the divisors of $d/m$. Each such exceptional $p\mid u$ can therefore account for at most one $d$, since $m$ is determined by $p$ and $x$. Discard at most $\omega(u)$ divisors. For all remaining choices $m=d$, so the chosen targets have distinct orders for $x$. Since $h$ is a power of two and the order of $s^h$ is $2d$, the order of $s$ is $2hd$.

Finally if $s$ is odd and $s\mid p^{e_p}+1$, lift first from the order of $p$ modulo $s$ to $2e_p$, and then to $s-1$. The order divides $s-1$ and is coprime to $s$, while $s\nmid p^{e_p}-1$. Thus $v_s(p^{e_p}+1)=v_s(p^{s-1}-1)+v_s(e_p)$. This proves the stated return bound.
