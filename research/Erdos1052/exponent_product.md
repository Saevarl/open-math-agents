# The divisor count of a unitary perfect number in terms of its radical

Let $n$ be unitary perfect, $S$ its set of prime divisors, $e_p=v_p(n)$,
$a=e_2$, and $R=\prod_{p\in S}p$. Write $\tau$ for the ordinary divisor
count. Then

$$
\tau(n)\le (a+1)\prod_{q\in S,\ q>2}\left(e_q+\frac{q-1}{2}\right)<R^2.
$$

There is also an integer divisibility bound for the part of each exponent
that exceeds the contributions from Fermat quotients. Write $p\to q$ when
$q\mid p^{e_p}+1$, and put $D=\prod_{p\in S}e_p$. Then

$$
\prod_{q\in S,\ q>2}q^{\,e_q-\sum_{p\to q}v_q(p^{q-1}-1)}\mid D .
$$

## Exact valuations

For an odd prime $q$ dividing $p^e+1$, where $p>1$ and $e\ge1$,

$$
v_q(p^e+1)=v_q(p^{q-1}-1)+v_q(e).
$$

Indeed, $q$ divides $p^{2e}-1$ and misses $p^e-1$. Apply the lifting-the-exponent
lemma to $p^{2e(q-1)}-1$ twice, first from $p^{2e}$ with exponent $q-1$, then
from $p^{q-1}$ with exponent $2e$. Fermat's theorem gives the divisibility at
the second base. Taking valuations of $\prod_{p\in S}(p^{e_p}+1)=2n$ gives

$$
e_q=\sum_{p\to q}\big(v_q(p^{q-1}-1)+v_q(e_p)\big)\qquad(q>2).
$$

The difference in the exponent of the displayed divisibility bound is therefore
nonnegative and at most $v_q(D)$. The Lean file checks the local identity,
the balance, and the upper bound by $v_q(D)$. It uses the repository's unitary
product formula from @adammcarter. [Lean proof](exponent_product.lean)

## Bounding the product

Here $n$ is even and has an odd prime divisor. Indeed, for odd $n$ with at
least two prime divisors the left side of the product identity is divisible
by four, and for a prime power $x>1$ the equation $x+1=2x$ is impossible.
Also $n=1$ fails the identity. Put $k=|S|\ge2$, $A=\log R$ and
$C=\sum_{p\in S}\log(p+1)$. All logs are natural.

For an odd prime $q$, set $h=(q-1)/2$. The two factors $p^h-1,p^h+1$
differ by two, so at most one contains $q$. Hence
$q^{v_q(p^{q-1}-1)}\le p^h+1\le(p+1)^h$. The source $q$ itself cannot
contribute to $q$. Put $D_q=q^{v_q(D)}$. The exact valuation formula yields

$$
(e_q+h)\log q \le hC+\log D_q.
$$

For each odd $p$, $v_2(p^{e_p}+1)\le v_2(p+1)$, by parity if $e_p$ is even
and the odd cofactor in the sum of odd powers if $e_p$ is odd. The binary
balance thus gives $(a+1)\log2\le C$. Define
$B=\log((a+1)\prod_{q>2}(e_q+(q-1)/2))$. Applying $\log(1+x)\le x$,
using $h\ge1$ and $\sum_{q>2}\log D_q\le\log D\le B$, gives

$$
(1-1/C)B\le U:=k\log C-\log\log 2+
\sum_{q\in S,\ q>2}\log\frac{q-1}{2\log q}.
$$

It remains to show $U<2A(1-1/C)$. Since $A<C$, replacing $q-1$ by $q$
shows that it suffices to have

$$
G:=A+\sum_{p\in S}\log\log p+k\log2-k\log C-2>0.
$$

For $2\le k\le5$ and largest prime below 13 we use the sharper inequality
directly on all 15 sets. Otherwise compare the sorted primes to the list
$2,3,5,7,9,\ldots,2k-1$. The latter bounds each entry below. We have $C>k$
at these lower bounds since $\log12>2$ and each further entry adds more
than one. Increasing a coordinate $x=\log p$ increases $G$ since the
partial derivative is $1+1/x-kp/((p+1)C)>0$. For $2\le k\le5$ with
largest prime at least 13, replace the last entry of the comparison list
by 13. Direct interval calculation proves $G>0$ for these four lists and
for the unmodified lists at $6\le k\le128$.

For the remaining induction put $r=2k+1$, $d=\log(r+1)$ and let $C_k$
be $C$ at the comparison list. We have
$C_k=\log(3\,2^{k-1}k!)\ge k(\log(2k)-1)$ by integrating $\log x$.
Subtracting successive values of $G$ gives

$$
G_{k+1}-G_k=\log\frac{2r\log r}{C_k+d}-k\log(1+d/C_k)
\ge\log\left(\frac{2r}{k+1}\frac{\log r}{d}\right)-\frac{kd}{C_k}.
$$

For $k\ge128$, we have $2r/(k+1)=4-2/(k+1)$, and $d-\log r\le1/r$
with $d>5$, so $\log r/d\ge99/100$. Also $d\le\log(2k)+1/k$ and
$\log(2k)>5$, giving $kd/C_k\le 1+(1+1/128)/4<13/10$.
The first term exceeds $\log(39/10)>13/10$. This completes the induction.
Finally $e_q+1\le e_q+(q-1)/2$ at all odd primes.

The finite checks use rational intervals for logarithms. Powers of two
reduce the argument to $[1,2]$, where the first fifteen terms of
$2\operatorname{atanh}((x-1)/(x+1))$ and a geometric bound for the
remainder enclose the logarithm. Running the script prints the exact
positive lower margins. [Interval certificate](exponent_product.py)

## Consequences and the remaining question

For specified $S$, each odd exponent lies in the explicit interval
$e_q\le \sum_{p\in S\setminus\{q\}}v_q(p^{q-1}-1)+\lfloor2\log_q R\rfloor$.
The binary balance gives $a+1\le\sum_{p\in S,\ p>2}\log_2(p+1)$.
Moreover, for $K>0$, the product of primes $q$ for which $e_q\ge q^K$
is strictly less than $R^{2/K}$, since the product of their $K$th powers is at most $D<R^2$. These estimates allow $R$ itself to grow.
An upper bound independent of the support would settle the finiteness
question. [Erdős problem 1052](https://www.erdosproblems.com/1052)

## A uniform asymptotic saving from Stewart's Fermat-quotient estimate

Put $A=\log R$. Uniformly as $R$ tends to infinity over unitary perfect
numbers,

$$
\log\tau(n)\le 2A-\left(\frac1{52}-o(1)\right)\frac{A}{\log\log A}.
$$

Stewart's Theorem 1.2 bounds $v_q(p^{q-1}-1)$, for large $q\ne p$,
by $F(q)\log p$ where $F(q)=q\exp(-\log q/(52\log\log q))$. The threshold
depends only on the number of distinct prime factors of the base, hence
is absolute for prime $p$. In particular the exact balance gives
$e_q\le (F(q)+2/\log q)A$. [Stewart, Theorem 1.2, equation (1.9) and
the following specialization](https://doi.org/10.1007/s11511-013-0105-y)

For the product estimate keep the sharper term $\log D_q/\log q$ in place of
$2A/\log q$. For all $q$ above a fixed $q_0$ we have $F(q)\ge1$, so

$$
\log(e_q+1)\le \log(A+1)+\log F(q)+
\frac{\log D_q}{(A+1)F(q)\log q}.
$$

All the error fractions sum to at most two since $D<R^2$. At each of the
finitely many smaller primes the elementary bounds above give $e_q+1\ll_q
A+1$ (indeed $C\ll A$ since $p+1\le p^2$). Summing gives

$$
\log\tau(n)\le A+k\log(A+1)-
\frac1{52}\sum_{q\in S,\,q>q_0}\frac{\log q}{\log\log q}+O(1).
$$

Write $L=\log\log A$. If $k\log(A+1)\le A-A/\sqrt L$, this already gives
more than the asserted saving. Otherwise $k\ge(1-o(1))A/\log A$. Since
$\log(k!)\le A$ we also have $k=O(A/\log A)$ and
$k\log(A+1)\le A+O(k\log\log A)=A+o(A/L)$, by
$\log(k!)\ge k\log k-k$. The summand is eventually increasing, and
the $i$th smallest prime base is at least $i$. Summing for
$k/\log k\le i\le k$ yields a lower bound
$(1-o(1))k\log k/\log\log k\ge(1-o(1))A/L$.
This proves the claimed saving.
