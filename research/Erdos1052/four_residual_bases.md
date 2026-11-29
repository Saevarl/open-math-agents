# Four distinct primes in the odd quotient

Write a unitary perfect number as $n=2^a m$ with $m$ odd, and put $Q=m/(2^a+1)$. The complete list with $\omega(Q)\le4$ is **$6,60,90,87360$**. Their quotients are $1,3,15,21$, so there are no examples with exactly four distinct primes in $Q$.

For $a\ge13$ there is a bound independent of $\omega(Q)$. After deleting any three distinct odd primes from the support of $Q$, the sum of the reciprocals of the remaining primes is greater than $2^{-15}$. In particular any family with $\omega(Q)\le K$ and $a\ge13$ has at least four residual prime bases, and the fourth smallest is less than $32768(K-3)$.

## Removing three primes

Suppose the remaining reciprocal sum $H$ is at most $2^{-15}$. The estimate after deleting two primes shows that each of the three reserved primes divides $Q$ and has reciprocal greater than $2^{-12}-2^{-15}$. They are all less than 8192. [Two-prime deletion estimate](three_residual_bases.md)

For an initial segment $J$ of the three reserved primes in increasing order, put $H'$ equal to the reciprocal sum of all primes of $Q$ outside $J$. In the argument below either $J$ contains all three, or all remaining reserved primes are at least $b>257$. In the latter case, with $k=3-|J|$, $H'\le H+k/b$. In both cases $H'<1/4$ and every prime outside $J$ in $Q$ exceeds 257.

The exact inverse abundancy of the odd components is $P=(1+2^{-a})/2$. Keep the components at $J$, and keep all other seed components whose successors have no odd prime divisor outside $J$. A seed is a prime dividing $2^a+1$. Write $P_0$ for the product of the retained inverse abundancy factors $x/(x+1)$. Omitted nonseed factors cost at most $H'$ in absolute product loss. Omitted seed successors are distinct; their binary parts are 2 or 4. Summing their reciprocals costs at most
$$
\frac34\prod_{p\in J}\frac p{p-1}\frac{H'}{1-H'}
\le\frac{105}{64}\frac{H'}{1-H'}\le3H'.
$$
Here the product over the three least odd primes bounds every product in the formula. Thus $P_0>1/2$ and $P\ge P_0-4H'$. [Product estimate and seed valuations](three_residual_bases.md)

The finite certificate verifies $P_0>1/2+2^{-12}$ for a completed triple, or $P_0>1/2+2^{-12}+4k/b$ when grouping triples with the same initial segment. Either conclusion gives $P>1/2+2^{-12}-4H>(1+2^{-13})/2$, a contradiction.

## What the certificate verifies

For each $p\in J$, enumerate exponents with $x=p^e\le256$ and one further case $x>256$. A short successor $x+1$ can have odd factors only in $J$. For a specified exponent, charge its successor's valuations to the other specified exponents. Every remaining budget is an upper bound because the sum of the valuations supplied by all odd rows at $p$ is $v_p(Q)\le v_p(n)$. A long component contributes a factor in $[256/257,1]$.

Apart from the possible pure seed component 3 when $a$ is odd, the other retained seed successors belong to
$$
w=h\prod_{p\in J}p^{j_p},\qquad h\in\{2,4\},\quad \sum j_p>0 .
$$
For specified exponents require $j_p\le e_p$. Summing $1/w$ gives $\frac34(\prod_{p\in J}\sum_j p^{-j}-1)$, with a finite or infinite geometric sum as appropriate. Subtract the individual terms through 2048 to bound the tail. Of the smaller candidates, keep only prime powers $w-1$ with base outside $J$ and compatible with the parity of $a$. The order of 2 modulo that base must be even and is 2 modulo 4 exactly for odd $a$. Require the budgets above and prohibit multiple components of the same base.

Enumerate subsets of these smaller candidates, including the pure seed when allowed. An upper bound for a continuation is its current product with all long components contributing 1. Discard a branch if this is at most $1/2$. A lower bound allows every remaining small candidate and multiplies by one minus the reciprocal tail, using the long-component lower bounds. If this exceeds the required threshold, every continuation passes. If neither test succeeds, check the branches that include or omit the next candidate. The checker fails if an unresolved branch survives.

All bounds use integers in units of $2^{-84}$; lower products round down, upper products and the initial tail round up, and terms subtracted from the tail round down. For a fixed prefix, if the stronger threshold with $4k/b$ succeeds, it covers all later triples in that prefix with next prime at least $b$. Otherwise extend by that prime and continue. The complete traversal visits 1 empty prefix, 54 singletons, 1,431 pairs, and 24,848 individual triples. [Reproducible certificate](four_residual_bases.py) [Lean loss inequality](residual_completion.lean)

## Exact enumeration

Suppose $\omega(Q)\le4$ and $a\ge13$. There must be four residual primes; each is less than 32768 by deleting the other three. Every nonseed base is one of them and contributes at most 15 to the binary valuation. Each seed contributes at most two. With $B=2^a+1$ and $\omega(B)\le5+(a+1)/4$ as in the preceding classification,
$$
a+1\le2\omega(B)+60\le70+(a+1)/2.
$$
Hence $a\le139$. The smaller exponents $a<13$ are included in this range.

The checker verifies the factorization of each $B$ for $1\le a\le139$. It chooses at most four seed exponents to raise and fills at most four missing odd components in increasing order. At each step, if the remaining abundancy is $U/V>1$ with $j$ components left, the least component is at most $(2^j-1)V/(U-V)$. The last component follows by exact division. From 157 integer completions, testing distinct prime-power bases, the chosen seed exponents, and the original identity leaves exactly the four numbers stated above. [Enumeration](three_residual_bases.py) [Lean binomial bound](residual_completion.lean)

This classifies the four-base case. A fifth residual prime is permitted in the full Erdős problem, as are unbounded support sizes.
