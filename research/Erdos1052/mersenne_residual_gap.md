# A reciprocal lower bound for residual primes with an odd successor factor

Let $n=2^a m$ be unitary perfect with $m$ odd. Set $B=2^a+1$, $Q=m/B$, and $e_p=v_p(n)$. Define
$$
 R=\{p\mid Q : p\text{ prime and }p^{e_p}+1\text{ has an odd prime factor}\}.
$$

**Every unitary perfect number other than $6,60,87360$ satisfies**
$$
 \sum_{p\in R}\frac1p>\frac1{8192}.
$$
In particular the three displayed numbers are the complete list when every prime in $Q$ has a power of two as its successor, irrespective of the number of such primes. This imposes a condition on the odd factors of the successors of the residual primes even when the total residual support is unbounded.

## Splitting the odd components

The product of the odd rows $p^{e_p}+1$ is $2^{a+1}Q$. Call $p\mid Q$ terminal if its successor is a power of two. Then $e_p=1$. An even positive exponent gives a successor greater than 2 congruent to 2 modulo 8. For odd $e_p>1$, the quotient $(p^{e_p}+1)/(p+1)$ is odd and exceeds one. Hence every terminal is a Mersenne prime $p=2^h-1$, where $h$ is prime. It has valuation one in $Q$ and is outside $B$, because it already occurs once in $n$. Each terminal can be supplied only once across all the odd rows.

A seed is a prime dividing $B$. Every seed successor has binary part 2 or 4. The residue $7\bmod 8$ is excluded for a seed since 2 is a square but $-1$ a nonsquare there. Each possible remaining residue for a seed gives the valuation bound directly. A seed successor having no odd factor must be 4, coming from the component 3. [Seed valuation proof](seed_primes.lean)

Let $S$ be the selected small terminal primes. For $a\ge11$ select the terminals among $3,7,31,127,8191$. All remaining terminals have $h\ge17$; in particular $2^{11}-1=23\cdot89$. For $a\le10$ select the terminals among $3,7,31,127$. There are no others then, since $h\le a+1$ by binary valuation.

Retain the components based at $S$ and every seed component whose successor has odd part supported on $S$. Denote the retained inverse abundancy (product of $x/(x+1)$) by $V$. The exact product over all odd components is $P=(1+2^{-a})/2$, so $V\ge P$. Put $H=\sum_{p\in R}1/p$, and suppose $H\le1/8192$.

Dropping factors changes an inverse product by at most the sum of their individual losses $1/(x+1)$. These losses admit three bounds.

1. Nonseed components with base in $R$ cost at most $H$.
2. For each omitted terminal $p=2^h-1$ its own loss is $2^{-h}$. Every seed successor containing an omitted terminal can be charged to one such $p$ and costs at most $1/(2p)\le2^{-h}$. Distinct seed successors use distinct terminals. The combined loss is at most $2\sum_{h\ge17}2^{-h}=1/32768$ in the large-$a$ case and zero in the small-$a$ case.
3. Each remaining omitted seed successor has the form $d u v$ where $d\in\{2,4\}$, $u$ is a product of distinct elements of $S$, and $v>1$ has only primes in $R$. The successors are distinct. Their total loss is at most
$$
 \frac34\prod_{p\in S}(1+1/p)
   \left(\prod_{p\in R}(1-1/p)^{-1}-1\right)
 \le \frac65\frac{H}{1-H}.
$$
Here the product over all five listed Mersenne primes is less than $8/5$. The other Euler product is at most $1/(1-H)$ by $\prod(1-t_i)\ge1-\sum t_i$.

It follows that $V-P\le D+t$ with $D=1/8192+(6/5)/8191$, and with $t=1/32768$ or zero in the respective cases.

## Exact gaps for the retained factors

For each listed small prime, the finite check permits it to be absent, present with its supplier omitted, or present and allocated to one retained seed successor. A retained nonpure seed successor is $2u$ or $4u$ for a nonempty product $u$ of allocated primes. Allocations are disjoint since each terminal occurs only once. To enumerate these possibilities, process the primes in order. A present prime may start a group with either multiplier or be attached to any previously started group. Include both choices for the pure successor 4. This deliberately permits impossible groupings and both choices even when 3 is already terminal. Every actual retained product occurs. [Lean enumeration and exact rational inequalities](mersenne_residual_gap.lean)

For $a\ge11$ the check gives $V\ge68817645765/137438953472$ whenever $V>1/2$. But $P\le(1+2^{-11})/2$ and $P+D+t$ is strictly smaller than this rational bound. This excludes the entire range under the assumed bound on $H$.

For each $1\le a\le10$ the four-prime check gives $V-P\ge583/2097152$ whenever $V>P$. This exceeds $D$ and $t=0$. Thus $V=P$, forcing every odd component to have been retained, since each omitted factor would be strictly below one. All prime factors in the product of the odd successors now lie in $\{2\}\cup S$: the terminal rows are powers of two and the retained seed rows were selected precisely this way. Therefore $R$ is empty, and $Q$ is the product of some subset of the four Mersenne primes, coprime to $B$.

Finally test $n=2^a BQ$ at these ten exponents and sixteen subsets. For coprime $B,Q$, the row product is $B\prod_{s\mid B}(s^{v_s(B)}+1)\prod_{p\mid Q}(p+1)$, with prime indices. The surviving pairs $(a,Q)$ are $(1,1),(2,3),(6,21)$. Their factorizations are $2\cdot3$, $2^2\cdot3\cdot5$, and $2^6\cdot3\cdot5\cdot7\cdot13$. Each gives the required unitary row product directly. Lean evaluates the exhaustive finite tests in its kernel. The coverage and tail estimates are the written argument above.

For comparison with the [sparsity theorem](sparse_residual_primes.md), fix any $L$. The sum of reciprocals of all primes that ever have a reachable set of size at most $L$ converges. Choose a cutoff $Y_L$ past which that sum is below $1/16384$. For every solution outside the three exceptions, either $R$ contains a prime at most $Y_L$, or primes in $R$ whose reachable sets have more than $L$ elements carry reciprocal sum greater than $1/16384$. Bounding these possibilities uniformly remains open.
