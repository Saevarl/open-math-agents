# Residual prime bases and prime factors of the binary exponent

Let $n=2^a m$ be unitary perfect, with $m$ odd, and put $Q=m/(2^a+1)$. Write $\omega$ for the number of distinct prime divisors and $\Omega$ for the number counted with multiplicity, with both functions zero at 1.

**For fixed $K,J$, there are only finitely many unitary perfect numbers with both $\omega(Q)\le K$ and $\omega(a)\le J$.** Thus along an infinite sequence of distinct examples with bounded $\omega(Q)$, the number of *distinct* primes in the binary exponent must tend to infinity. The last section proves this by applying real and $\ell$-adic logarithm estimates to the same cyclotomic quotient.

**For any fixed $K,J$, there are only finitely many unitary perfect numbers with $\omega(Q)\le K$ and $\Omega(a)\le J$. There is an effectively computable upper bound for these numbers.** The individual prime factors of $a$ may vary. The exponents at the prime divisors of $Q$ and the number of primes dividing $2^a+1$ are unrestricted.

For prime $a$ one explicit bound is
$$
a\le 2^{(2K+4)(3^{K+2}-1)}.
$$
In particular, along any sequence of unitary perfect numbers with prime binary exponent $a\to\infty$, the residual support has size at least $(\log\log a)/\log 3-O(\log\log\log a)$. This restriction applies even when the support is too large for individual support searches.

## Many components have uniformly bounded size

Write $x_1<x_2<\ldots$ for the odd prime-power components $p^{v_p(n)}$. Their successors $x_i+1$ are distinct and supported on the set $S$ of primes dividing $2Q$, of size at most $K+1$. This follows by removing $2^a+1$ from the unitary product identity. For $Y\ge1$, bounding each $d^{-1}$ in the tail by $Y^{-1/2}d^{-1/2}$ gives
$$
\sum_{x_i+1\ge Y}\frac1{x_i+1}
\le\frac1{\sqrt Y}\prod_{p\in S}(1-p^{-1/2})^{-1}
\le\frac{C}{\sqrt Y},\qquad C=4^{K+1}.
$$
The last bound uses $(1-2^{-1/2})^{-1}<4$. Distinctness lets the geometric series count each successor at most once. [Lean tail inequality](residual_exponent_factors.lean)

Define $D_0=1$ and $D_{i+1}=16C^2 D_i^3$. Thus
$$
D_i=2^{(2K+4)(3^i-1)} .
$$
If $2^a\ge2D_j$, at least $j$ odd components exist and the product of their first $j$ successors is at most $D_j$. To prove this, let $P_i$ be the product of $x/(x+1)$ for the first $i$ components. The full product is $P=(1+2^{-a})/2$; hence $P_i\ge P>1/2$. If the prefix denominator is at most $D_i$, integer separation gives $P_i-1/2\ge1/(2D_i)$. Since $i<j$ and $2^a\ge2D_j$, one has $P_i-P\ge1/(4D_i)>0$. There is another component. Also
$$
P_i-P\le\sum_{t>i}\frac1{x_t+1}\le\frac{C}{\sqrt{x_{i+1}+1}}.
$$
It follows that $x_{i+1}+1\le16C^2D_i^2$, giving the induction step for the prefix denominator. In particular every one of the first $j$ bases is less than $D_j$.

## Extracting a new prime factor from the exponent

Suppose $d\mid a$ and take $j=K+2d+1$. If $2^a\ge2D_j$, at most $K$ of the first $j$ bases can be outside $2^a+1$, because each nonseed base divides $Q$. Thus at least $2d+1$ distinct primes below $D_j$ divide $2^a+1$. The number $2^{2d}-1$ has fewer than $2d$ distinct prime divisors, by its size. Choose one of the small seeds $s$ not dividing $2^{2d}-1$.

The order $t$ of 2 modulo $s$ divides $2a$, does not divide $2d$, and is at most $s-1<D_j$. If $t$ were coprime to $a/d$, its divisibility into $(2d)(a/d)$ would force $t\mid 2d$. Hence some prime $\ell<D_j$ divides $a/d$. This also detects a new occurrence of a prime already dividing $d$. [Lean order-divisibility step](residual_exponent_factors.lean)

Here is an effective recursion. At a node $d$, either $a\le\lceil\log_2(2D_{K+2d+1})\rceil$ or $a$ is divisible by $d\ell$ for one of the finitely many primes $\ell<D_{K+2d+1}$. Start with $d=1$. Each extension raises $\Omega(d)$ by one. At depth $J$ one must have $a=d$ if $\Omega(a)\le J$. Taking the maximum of the node bounds and leaf values bounds $a$. The binary valuation of the unitary identity then bounds the number of odd components by $a+1$. A bound on the number of components bounds $n$ effectively by the completion inequality. [Completion inequality](component_size.lean)

For prime $a$, already at $d=1$ the only odd prime dividing $2^2-1$ is 3. Thus $j=K+2$ suffices. If $2^a\ge2D_j$ the extracted prime must be $a$ itself, so $a<D_j$. If $2^a<2D_j$, then also $a\le D_j$. The displayed prime-exponent bound and its logarithmic consequence follow.

## Allowing arbitrary powers at the prime divisors of the exponent

Suppose there were infinitely many distinct solutions with both support counts bounded. Finiteness for bounded $a$ lets us take $a\to\infty$. Pass to a subsequence where the ordered prime factors of each of $a$ and $Q$, listed without repetition, have constant list lengths and each coordinate either is fixed or tends to infinity. Let $A,R$ be their respective sets of fixed coordinates. For each $p\in A$ we may also assume that $v_p(a)$ is fixed or tends to infinity. [Subbarao and Warren, Theorem 3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf)

There is a seed prime of bounded size by the prefix estimate with $j=K+1$. For each such seed $s$, the multiplicative order of $2$ modulo $s$ has 2-adic valuation exactly $1+v_2(a)$, since $2^a=-1\bmod s$. We may therefore fix $u=2^{v_2(a)}$ along the subsequence. At least one odd $\ell\in A$ has $v_\ell(a)\to\infty$. Otherwise $d=\prod_{p\in A}p^{v_p(a)}$ is fixed, and the extraction lemma forces a bounded prime divisor of $a/d$, whereas every prime divisor of that quotient tends to infinity.

For each $h\ge1$ set $d_h=u\ell^h$ and
$$
 V_h=\frac{2^{d_h}+1}{2^{d_{h-1}}+1},\qquad E_h=d_h-d_{h-1}.
$$
Writing $x=2^{d_{h-1}}$, the quotient is the alternating sum $\sum_{i=0}^{\ell-1}(-x)^i$. Modulo any common prime divisor of $V_h$ and $x+1$ this sum equals $\ell$. Also $v_\ell(V_h)\le1$. If $\ell\mid x+1$ this follows by lifting the exponent, and otherwise Fermat's congruence gives $V_h\equiv1\bmod\ell$. Hence for large $h$ the quotient has a prime divisor other than $\ell$. Each such divisor $s$ has order exactly $2u\ell^h$ for the base 2. Indeed its order divides $2d_h$ and fails to divide $d_h$, giving the full 2-part. If its $\ell$-part divided $\ell^{h-1}$, then $2^{d_{h-1}}\equiv-1\bmod s$, which the common-divisor calculation excludes. [Lean identities for the alternating sum](residual_exponent_factors.lean)

Take $h$ large enough that these primes $s$ all exceed the elements of $A\cup R$. Put $f_s=v_s(V_h)$. For this **fixed** $h$, choose a sufficiently late sequence member. Then $a/d_h$ is an odd integer, and all moving prime coordinates of $a$ and $Q$ exceed every $s^{f_s}+1$ in this finite layer. In particular $s\nmid aQ$. Since $s\nmid 2^{d_{h-1}}+1$, lifting the exponent gives
$$
 v_s(n)=v_s(2^a+1)=v_s(2^{d_h}+1)+v_s(a/d_h)=f_s .
$$
Consequently the actual row $s^{f_s}+1$ is supported on the **fixed** set $S=\{2\}\cup R$. Indeed all its odd prime divisors divide $Q$ and none can be a moving prime. The sequence member can depend on $h$; the same $S,u,\ell$ work for all large $h$.

Since $s\equiv1\bmod\ell^h$, the integer $U=(s^{f_s}+1)/2>1$ satisfies $U\equiv1\bmod\ell^h$. Its prime factors lie in $S\setminus\{\ell\}$. The fixed-base consequence of Yu's Theorem 1 is $v_\ell(U-1)\le c_1\log\max(3,\max_p v_p(U))$. The field in the theorem can be taken to contain $i$ if needed; its ramification index only changes the fixed constant. Each exponent is at most $\log U/\log2$. Thus for suitable fixed $c_2,\eta>0$ and every sufficiently large $h$,
$$
 \log(s^{f_s})\ \ge\ c_2 d_h^\eta .
$$
Here one can take any sufficiently small positive $\eta<1/(c_1\log\ell)$. The bound holds uniformly over all the primes in the layer. [Yu, *p-adic logarithmic forms and group varieties II*, Theorem 1, equations (1.8)–(1.9)](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf)

Replace each of these prime powers by its successor in the product for $V_h$:
$$
 W_h=\ell^{v_\ell(V_h)}\prod_{s\mid V_h,\ s\ne\ell}(s^{f_s}+1),\qquad
 \frac{W_h}{2^{E_h}}
 =\frac{1+2^{-d_h}}{1+2^{-d_{h-1}}}
   \prod_{s\mid V_h,\ s\ne\ell}(1+s^{-f_s}).
$$
There are at most $O(d_h)$ factors, by the size of $V_h$. Taking logarithms, the absolute value of the logarithm of the displayed ratio is at most
$$
 2^{-d_{h-1}} + O\!\left(d_h\exp(-c_2 d_h^\eta)\right).
$$
On the other hand $W_h$ has an odd prime factor. Each large $h$ has a prime $s\ne\ell$ as above, and its row has binary part at most four. This follows from the seed congruence $s\not\equiv7\bmod8$, and the row exceeds four. Thus the logarithm is nonzero. It is a linear form in real logarithms of the fixed primes in $S\cup\{\ell\}$. All its integral coefficients are $O(d_h)$ since $\log W_h=O(d_h)$. Matveev's fixed-base lower bound for its absolute value is $d_h^{-c_3}$ for some fixed $c_3>0$ and all sufficiently large $h$. The upper estimate is smaller than every inverse power of $d_h$. This contradiction proves finiteness under the two distinct-prime bounds. [Seed congruence and binary valuation](seed_primes.lean) [Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers II*](https://www.mathnet.ru/eng/im314)

## A uniform restriction on small primes of the exponent

A stronger consequence allows both support sizes to vary. For every $K,J$ there are $\delta>0$, $Y$ and $N$ such that every unitary perfect $n>N$ satisfies at least one of the following:

1. The exponent $a$ has more than $J$ distinct prime divisors at most $Y$.
2. After deleting *any* $K$ odd primes, the sum of reciprocals of the remaining prime divisors of $Q$ exceeds $\delta$.

For if this fails, take $n_i\to\infty$ with at most $J$ prime divisors of $a_i$ up to $i$, and a list of at most $K$ deleted primes for which the residual sum is at most $1/i$. Pass to a subsequence where the fixed coordinates of the sorted deletion list form a finite set $R$ and every other coordinate tends to infinity. Hence
$$
 H_i=\sum_{p\mid Q_i,\ p\notin R}1/p\longrightarrow0 .
$$
After a diagonal subsequence, divisibility of $a_i$ by every fixed prime eventually stabilizes and each valuation is constant or tends to infinity. The set $A$ of eventually present primes has size at most $J$. Otherwise $J+1$ of its members would eventually violate the cutoff $i$.

The reciprocals of the odd row successors still have a uniformly small tail along this subsequence. Those supported on $\{2\}\cup R$ satisfy the square-root bound with $C=4^{|R|+1}$. All the others together cost at most
$$
 \prod_{p\in\{2\}\cup R}(1-1/p)^{-1}\,\frac{H_i}{1-H_i}
$$
for $H_i<1$. Indeed each distinct successor is one of the integers supported on the union of $\{2\}\cup R$ and the outside primes, with a nontrivial factor from outside. The Euler product over outside primes minus one is bounded by $H_i/(1-H_i)$.

The prefix induction therefore still bounds the first $j$ components independently of $i$, for each fixed $j$ and all sufficiently large $i$. At each of its finitely many steps take $i$ large enough to make the outside contribution less than $1/(8D)$, where $D$ bounds the prefix denominator at that step. The rational gap is at least $1/(4D)$, so the square-root bound on the next successor applies with $8D$ in place of $4D$. Among these bounded bases, at most $|R|$ can belong to $Q_i$ for large $i$, since $H_i\to0$. The bounded-seed and new-exponent-prime arguments now apply with $|R|$ in place of $K$ and these enlarged prefix bounds. In the extraction at fixed $d$ all primes outside $A$ up to the resulting bound eventually fail to divide $a_i$.

This again gives a fixed odd $\ell$ with $v_\ell(a_i)\to\infty$. The cyclotomic argument uses only the following facts for each fixed layer. Its primitive primes eventually avoid $a_i$ because they exceed $A$, and the small primes dividing $Q_i$ eventually lie in $R$ because $H_i\to0$. Thus the same two logarithm estimates give the contradiction.

In particular, within a family with $\omega(Q)\le K$, arbitrarily many distinct primes from bounded intervals must divide $a$ as $n$ grows: for each $J$ a single cutoff $Y(K,J)$ works for all sufficiently large members. The elementary recursion gives effective bounds when $\Omega(a)$ is bounded. For the two distinct-prime bounds, the algorithm below also makes finiteness effective. The general reciprocal dichotomy was proved by subsequences. Their proofs use the published logarithm bounds; Lean checks the auxiliary identities. The unrestricted conjecture still allows the reciprocal mass of the residual primes, or the number of small prime divisors of the exponent, to escape these restrictions.

## An effective procedure with both distinct-prime counts bounded

For fixed $K,J$ one can compute a bound for all the solutions with $\omega(Q)\le K$ and $\omega(a)\le J$. The procedure uses explicitly testable layer witnesses. Its running time can be enormous.

For finite sets $A,R$ of already identified primes in $a,Q$, fix $u$ a power of two and an odd prime $\ell\in A$. Search $h=1,2,\dots$, factoring $V_h$ by any terminating integer algorithm, until finding a prime $s\mid V_h$ outside $A\cup R\cup\{2,\ell\}$ and an odd prime $r\notin R$ dividing $s^{f_s}+1$. This search terminates. If arbitrarily large layers contained no witness, all their primitive prime powers would have successors supported on $\{2\}\cup R$, since every primitive prime exceeds the finite excluded set when $h$ is large. Yu's estimate and Matveev's lower bound exclude exactly that possibility. This argument for termination uses the integers $V_h$ themselves and is independent of a hypothetical sequence of solutions.

As an example, $u=1$, $\ell=3$, $A=\{3\}$, $R=\{3,7,17,67,727\}$ gives $V_2=57=3\cdot19$. The successor $19+1$ has the outside factor 5. Whenever $a$ is odd and divisible by 9, at least one of $19\mid a$, $19\mid Q$, $5\mid Q$ holds. Indeed, if 19 divides neither $a$ nor $Q$, lifting the exponent shows its component is exactly 19, whose row sends 5 to $Q$. [Lean valuation and witness implications](residual_exponent_factors.lean)

The general procedure starts with $A=R=\varnothing$. For $2^a<2D_{K+1}$ there is already an explicit bound on $a$. Otherwise the prefix lemma supplies a seed $s<D_{K+1}$, so $2^{v_2(a)+1}\le\operatorname{ord}_s(2)<D_{K+1}$. Enumerate the finitely many possible $u=2^{v_2(a)}$ within that bound. At a node $(A,R,u)$ find one witness $(h_\ell,s_\ell,r_\ell)$ for each odd $\ell\in A$.

* If $\ell^{h_\ell}\mid a$ for one such $\ell$, then $u\ell^{h_\ell}\mid a$ with odd quotient. If $s_\ell$ divides neither $a$ nor $Q$, its component in $n$ is exactly $s_\ell^{f_{s_\ell}}$, and hence $r_\ell\mid Q$. The three alternatives each add a new prime to $A$ or $R$.
* Otherwise the part of $a$ supported on $A\cup\{2\}$ is one of finitely many integers $d=u\prod_{\ell\in A,\ \ell\text{ odd}}\ell^{b_\ell}$ with $0\le b_\ell<h_\ell$. Choose the case matching the exact exponents. The extraction lemma either gives an explicit bound on $a$, or forces a prime $p<D_{K+2d+1}$ dividing $a/d$. Such a prime is odd and outside $A$ because the full known powers were removed. Enumerate the possible $p$ and add it to $A$.

Discard children with $|A|>J$ or $|R|>K$. Every extension increases $|A|+|R|$, the branching is finite, and every witness search terminates. The resulting finite tree computes an upper bound on $a$, then on $n$ by completion. No numerical evaluation of Baker-type constants is needed. A second argument bounds $v_\ell(a)$ for each fixed $\ell$ even when the number of other exponent primes is unrestricted. [Valuation argument](binary_exponent_valuations.md)
