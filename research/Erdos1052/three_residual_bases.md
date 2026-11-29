# Three distinct primes in the odd quotient

Let $n=2^a m$ be unitary perfect, $m$ odd, and $Q=m/(2^a+1)$. **The complete list with $\omega(Q)\le3$ is $6,60,90,87360$.** In particular none has exactly three distinct prime divisors in $Q$. This imposes no exponent restrictions.

The underlying estimate applies even when $Q$ has arbitrarily many distinct prime factors. For $a\ge12$, after deleting any two distinct odd primes $p,q$, the remaining primes of $Q$ satisfy
$$
H=\sum_{r\mid Q,\ r\ne p,q}\frac1r>\frac1{4096}.
$$
Consequently, in any class with $\omega(Q)\le K$ and $a\ge12$, its third smallest residual prime is less than $4096(K-2)$. The former one-prime deletion estimate already controls the first two. [One-prime estimate](two_residual_bases.md)

## Separating the two reserved bases

Suppose $H\le1/4096$. Removing either reserved prime individually leaves reciprocal sum greater than $1/1024$. Hence both $p,q$ divide $Q$ and each is less than $4096/3<2048$. Write $e=v_p(n),f=v_q(n)$ and $D=\{r:r\mid Q,\ r\ne p,q\}$. The full inverse abundancy product over the odd components $x$ is
$$
P=\prod_x\frac{x}{x+1}=\frac{1+2^{-a}}2.
$$

Keep the components at $p,q$, together with each other seed component whose successor is divisible by no member of $D$. Here a seed is a prime dividing $2^a+1$. Call the retained product $P_0$. Omitted nonseed bases belong to $D$, so their loss is at most $H$. Other omitted components are seed rows with a member of $D$ in their successor. These successors are distinct integers and have binary part 2 or 4. Summing their reciprocals over all possibilities gives
$$
T\le \frac34\frac{p}{p-1}\frac{q}{q-1}
\left(\prod_{r\in D}(1-1/r)^{-1}-1\right)
\le\frac{45}{32}\frac{H}{1-H}\le2H.
$$
The product inequality $\prod(1-u_i)\ge1-\sum u_i$ therefore gives $P_0-H-T\le P\le P_0$. In particular $P_0>1/2$. [Seed valuation proof](seed_primes.lean)

We certify $P_0>501/1000$ by finite rational arithmetic. Call a reserved component short if its value is at most 256. For a short $p^e$, its successor is at most 257, while each prime in $D$ is at least 4096. Thus $p^e+1$ has no odd prime factor other than $q$. The same restriction with $p,q$ exchanged applies to a short $q^f$. A longer component contributes an inverse factor at least $256/257$.

Apart from the reserved components, the only possible pure binary successor is 4, contributed by the seed 3 when $a$ is odd. For the other retained seeds the candidate successors are
$$
s=h p^i q^j,\qquad h\in\{2,4\},\quad i+j>0 .
$$
A candidate is possible only when $s-1$ is an odd prime power with base $b$ outside $\{p,q\}$. Since $2^a=-1\pmod b$, the order of 2 modulo $b$ must be even, and it is 2 modulo 4 exactly when $a$ is odd. These are necessary filters; any extra candidates only decrease the lower bound.

* **At least one long component.** The sum of all candidate reciprocals is $S=\frac34(\frac p{p-1}\frac q{q-1}-1)$. First try the lower bound obtained by including both reserved components at exponent one, allowing 3 when outside the pair, and multiplying by $1-S$. For the remaining pairs, enumerate the possible short exponents, the long alternative and both parities of $a$. In each case subtract from $S$ every candidate $1/s$ with $s\le1024$, retaining the resulting exact tail. Multiply the reserved and pure lower factors by $(s-1)/s$ for each candidate up to 1024 passing the filters, also requiring $i\le e$ or $j\le f$ whenever the corresponding exponent is specified. Multiply by one minus the tail. The checker verifies the required strict inequality for all 47,278 prime pairs through 2048; 1,352 exponent and parity cases require the second stage.
* **Both components short.** Both bases are at most 256. Start with their exact inverse factors. List the pure candidate if allowed and the other filtered seed successors with $i\le e,j\le f$. Enumerate subsets with distinct bases and total exponents in the odd parts at most $e,f$. The valuation identity makes these necessary budgets. As products only decrease, prune a subset once its product is at most $1/2$: it cannot extend to the actual $P_0$. The smallest surviving product in the 42 possible parameter cases is $65/128$.

Thus $P>501/1000-3/4096>(1+2^{-12})/2$, contrary to $a\ge12$. This proves the reciprocal estimate. [Exact rational certificate](three_residual_bases.py) [Lean arithmetic](three_residual_bases.lean)

## Exhausting the cases with at most three bases

For $a\ge12$ the deletion estimate requires at least three distinct residual bases. If exactly three occur, each is less than 4096, by deleting the other two. Their two least bases are less than 2048 by the one-prime deletion estimate. Every nonseed is one of these three. Its binary weight is at most $v_2(r+1)$, so all nonseeds together contribute at most $11+11+12=34$ binary units. Each seed contributes at most two. Since there are five odd primes below 16 and $B=2^a+1<2^{a+1}$, we have $\omega(B)\le5+(a+1)/4$. Consequently
$$
a+1\le2\omega(B)+34\le44+(a+1)/2,\qquad a\le87 .
$$
This also bounds all the cases with $a<12$.

For each $1\le a\le87$, the checker verifies the prime factorization of $B$. Fix the binary component and all seed powers except a chosen subset of at most three whose exponents are raised. The remaining $k\le3$ unknown components are distinct odd prime powers in increasing order. For the fixed components let $U=2\prod x$ and $V=\prod(x+1)$. If $k>0$, then $U>V$. The least remaining component $y$ satisfies $y\le(2^k-1)V/(U-V)$ because the product of the remaining factors is at most $(1+1/y)^k\le1+(2^k-1)/y$. Recurse over the odd integers allowed by this bound, with the final component determined by exact division. When $k=0$ require $U=V$. There are 32 resulting integer completions before checking prime powers, disjoint bases and which seed exponents were raised. The four stated solutions remain, and their full unitary identities are checked directly. [Checker](three_residual_bases.py) [Lean three-component bound](three_residual_bases.lean)

This extends the two-base classification. The unrestricted parent also permits a fourth residual base and larger supports.
