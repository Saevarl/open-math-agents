# A reciprocal gap after deleting one nonterminal residual prime

Let $n=2^a m$ be unitary perfect with $m$ odd, put $B=2^a+1$, $Q=m/B$, and let $e_q=v_q(n)$. Let $R$ be the primes $q\mid Q$ for which $q^{e_q}+1$ has an odd prime factor. Call these primes nonterminal. A prime of $Q$ outside $R$ is terminal.

**For every unitary perfect $n$ outside $6,60,87360$ and every prime $p$,**
$$
 \sum_{q\in R,\ q\ne p}\frac1q>\frac1{16384}.
$$
Consequently there are at least two distinct nonterminal residual primes in every other solution. This applies with arbitrarily many terminal primes, arbitrarily many other nonterminal primes, and unrestricted exponents. [Exact search](two_nonterminal_primes.py) [Lean small-exponent gap and auxiliary inequalities](two_nonterminal_primes.lean)

The previous gap without deletion gives $\sum_{q\in R}1/q>1/8192$. Under a putative counterexample we therefore have $p\in R$, $p<16384$ and $T=\sum_{q\in R\setminus\{p\}}1/q\le1/16384$. Every other nonterminal is at least 16384. Write $x=p^{e_p}$. Every terminal is a simple Mersenne prime, outside $B$, and its valuation of one is its entire capacity across all odd successors. A seed is a prime dividing $B$; its successor has binary part 2 or 4. [Preceding reciprocal gap, terminal and seed facts](mersenne_residual_gap.md)

## Losses shared by the two searches for $a\ge11$

Write $P=(1+2^{-a})/2$ for the exact inverse abundancy of all odd components. If a set of components is retained, its inverse abundancy $V$ satisfies $V\ge P$. The difference is at most the sum of $1/(u+1)$ over omitted components $u$. Put $M=\{3,7,31,127,8191\}$ and let $S$ be the actual terminal primes in $M$. Each terminal outside $M$ has the form $2^j-1$ with $j\ge17$. Its own loss and the loss of seed rows that contain such a terminal total at most $2\sum_{j\ge17}2^{-j}=1/32768$, because a terminal occurs only once.

Omitted nonseed components with bases in $R\setminus\{p\}$ cost at most $T$. For seed rows with no large terminal but with an odd factor from $R\setminus\{p\}$, sum over all possible distinct successors. Their binary factors are 2 or 4, their factors from $S$ are squarefree, and the factor at $p$ may have any exponent. Their total cost is at most
$$
 \frac34\prod_{q\in S}(1+1/q)(1-1/p)^{-1}\frac T{1-T}
 \le \frac95\frac T{1-T}.
$$
This uses $\prod_{q\in M}(1+1/q)<8/5$, $p\ge3$, and the Euler-product inequality from the preceding gap. Write $D=1/16384+(9/5)/16383$ for the bound on the two losses involving $R\setminus\{p\}$.

## When $x<16384$

Every odd factor of $x+1$ is strictly below 16384 and differs from $p$. Hence its odd part is a nonempty product of distinct terminals in $M$; the largest possible odd factor is at most 8191. Enumerating all prime powers $x<16384$ with this property gives 30 pairs $(p,e_p)$. For each pair, retain $x$, the small terminals, and all seed components other than $x$ whose successors have odd part supported on $S\cup\{p\}$. Terminals dividing $x+1$ are mandatory and already consumed. Every other present small terminal may be used once, and the budget at $p$ is at most $e_p$. The finite check permits each available factor to be unused, to start a seed successor with multiplier 2 or 4, or to join an existing successor. It also permits the pure successor 4 unless the component at 3 is already used. This covers every retained product, even allowing impossible seed groups.

Among all these products with $V>1/2$, the least $V-1/2$ is $507793/1073741824$, attained at $(61,1)$. But $P-1/2\le1/4096$ and $V-P\le D+1/32768$. The sum of these upper bounds is strictly below that gap.

## When $x\ge16384$

Omit $x$ at cost at most $1/16384$. Retain the small terminals and all other seed components whose successors have odd part supported on $S\cup\{p\}$ and are at most $Y=2^{22}$. Such successors have form $y=b u p^j$ where $b\in\{2,4\}$ and $u$ is a product of distinct members of $S$. For each fixed $b,u$ the reciprocal sum from $y>Y$ is at most $p/((p-1)Y)$ by a geometric series. Putting $m_S=|S|$, a genuine retained product must satisfy
$$
 \frac12<V\le\frac12+
 \frac1{4096}+\frac1{16384}+D+\frac1{32768}
       +\frac{2^{m_S+1}p}{(p-1)Y}.
$$

The checker enumerates all 1,899 odd primes $p<16384$ and all subsets $S\subseteq M\setminus\{p\}$. From each possible $y\le Y$, retain it as an option only if $y-1=r^f$ is a prime power with $r\notin S\cup\{p\}$. Trial division suffices. Each actual seed prime $r$ has $v_2(\operatorname{ord}_r2)=v_2(a)+1$, since the order divides $2a$ and does not divide $a$. Thus the options in a genuine subset have a common positive order valuation. Process each occurring positive valuation. The empty choice is also covered when the actual valuation is absent from the options.

Start the subset search with $V=\prod_{q\in S}q/(q+1)$. Include or skip each option, permitting distinct seed bases and disjoint terminal allocations. Prune when $V\le1/2$, or when $V$ exceeds the upper endpoint plus the sum of all remaining $1/y$. The latter sum bounds every further decrease. All possible intervals are excluded in 229,922 visited search nodes. These are exact rational comparisons.

## Binary exponents through ten

Here $B\le1025$, so no prime in $R\setminus\{p\}$ divides $B$. Every seed $r\ne p$ consequently occurs to exactly its exponent in $B$: otherwise $r$ would divide $Q$, while terminals lie outside $B$. Terminals have binary weight $j\le a+1\le11$, so all lie among $3,7,31,127$.

For $x\ge16384$, retain all seed components except $x$ and all terminals. The omitted $x$ and the remaining nonseeds give $0<V-P\le 2/16384$. For each of the ten $B$, enumerate all subsets of the four terminals coprime to $B$, and either omit no seed or omit one of the prime-power components of $B$. Among all the resulting products with $V>P$ the least gap is $757/131072>2/16384$. This calculation was independently checked in the Lean kernel.

For $x<16384$ there cannot be another nonterminal prime. Indeed none is supplied by the binary row, a terminal row, $x+1$, or a seed row other than $x+1$ (the latter rows are at most $B+1$). If the other nonterminals formed a nonempty set, the product of their full components would divide the product of the odd parts of their own rows, by the exact valuation budgets. Each odd part is positive and strictly smaller than its component. This is impossible.

It remains to test the 30 small pairs against the ten binary exponents. Choose a subset of the four terminals with product $L$, coprime to $B$ and excluding $p$. Require $v_p(B)<e_p$ since $p\mid Q$. The only possible number is $n=2^a (B/p^{v_p(B)})p^{e_p}L$. The checker evaluates its unitary divisor product directly by trial division of the seed part. None of these candidates is unitary perfect. This completes the proof for every $a$. For each of $6,60,87360$, $R$ is empty.

The global argument and the large-component enumeration are a written proof and a reproducible exact-arithmetic certificate. The Lean file checks the small-binary gap, the strict product inequality and rational comparisons. The number of nonterminal primes in an unrestricted unitary perfect number still has no upper bound here.
