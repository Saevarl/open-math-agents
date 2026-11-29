# Large prime factors after removing the binary successor

Let $n=2^a m$ be unitary perfect with $m$ odd. Its prime-power rows satisfy $\prod_{p\mid n}(p^{e_p}+1)=2n$, where $e_p=v_p(n)$. The binary row $B=2^a+1$ divides $m$. Fix a real cutoff $Y\ge3$ and an integer $k\ge0$. From $m/B$ discard its prime factors at most $Y$ and then delete any $k$ of the remaining prime factors, counting occurrences with multiplicity. If fewer than $k$ remain, delete all of them. Call the product left over $M$.

**Theorem.** There exist $\delta>0$ and $n_0$, depending only on $Y,k$, such that $M\ge n^\delta$ for every unitary perfect $n\ge n_0$. This holds in particular upon deleting the $k$ largest occurrences. Consequently any infinite sequence of distinct unitary perfect numbers must have arbitrarily many prime factors above $Y$ in $m/B$, counted with multiplicity, and the count tends to infinity along the sequence.

Two consequences allow other descriptions of the remaining primes.

* For every fixed $Y$ and $\varepsilon>0$, primes $Y<p<n^\varepsilon$ in $m/B$ carry a product at least $n^{\delta(Y,\varepsilon)}$ for sufficiently large $n$. There are at most $\lfloor1/\varepsilon\rfloor$ occurrences with $p\ge n^\varepsilon$ in all of $n$, so the theorem permits their removal.
* In a hypothetical infinite family with bounded $\omega(m/B)$, pass to a subsequence on which the ordered bases are each fixed or tend to infinity, and their multiplicities are each fixed or tend to infinity. Choose $Y$ above the fixed bases and delete all occurrences at the growing bases of fixed multiplicity. One of the remaining prime powers $p^{v_p(m/B)}$ must have logarithm $\gg\log n$. Both its base and its exponent tend to infinity. In particular $\log p=o(\log n)$. The implicit constant here can depend on the subsequence.

The proof is ineffective. It does not put an upper bound on that count for an unrestricted unitary perfect number.

## A small prime power of large logarithmic size

Suppose the assertion fails. Choose a sequence with $n\to\infty$ and $\log M=o(\log n)$. View the deleted occurrences as marks placed in the odd rows that supply them. This is possible because the odd prime factors of the product of the odd rows are exactly those of $m/B$. Let $S_0=\prod_{2<p\le Y}p^{e_p}$. Call the primes dividing $B$ seeds.

Set aside the following components of $n$.

1. All odd prime powers with base at most $Y$.
2. Every seed component above $Y$ whose row contains no marked occurrence.
3. Every nonseed component above $Y$ whose base has no marked occurrence.

The product of the second group is bounded by the product of its rows. Their odd parts together divide $S_0M$, since they contain no marked occurrence. Each such row has binary part at most four. Indeed $s\mid 2^a+1$ excludes $s\equiv7\pmod8$ for an odd prime $s$ (the order of 2 would both be even and divide the odd number $(s-1)/2$). The valuation of $s^f+1$ is then at most two for every $f\ge1$. The product of the third group divides $M$, as the binary row supplies none of those prime powers. Thus the entire product set aside is
$$
D\le S_0^2 M^2\,4^{\omega(B)}.
$$
At most $2k+1$ components remain: the binary component, at most $k$ seed rows with a mark, and at most $k$ large nonseed bases with a mark.

The completion inequality gives $n\le(2hD)^{2^h}$ for $h$ remaining components. Also $\omega(B)=o(\log n)$ because $B\le n$ and the product of $j$ distinct primes is at least $(j+1)!$. In our sequence these estimates force $\log S_0\gg_k\log n$. Pass to a subsequence and fix an odd $r\le Y$ such that $X=r^{e_r}$ has $\log X\gg_{Y,k}\log n$. [Completion inequality](component_size.lean) [Binary valuation at seed primes](seed_primes.lean)

## Eliminating all marked primes of large logarithmic size

Pass to a subsequence on which the number of distinct marked bases is fixed and, in increasing order, each ratio $\log p/\log n$ has a limit. List the bases with positive limit as $p_1,\ldots,p_h$. Their exponents $d_i=v_{p_i}(n)$ are bounded since $p_i^{d_i}\le n$. Fix these exponents on a further subsequence. Write their exact rows and the row of $r$ as
$$
p_i^{d_i}+1=A_i\prod_j p_j^{m_{ij}},\qquad
X+1=A_0\prod_j p_j^{b_j}.
$$
Take the **full** factors at the listed primes out of each coefficient. All exponents $m_{ij},b_j$ are bounded by $d_j$, so may be fixed. The positive integers $A_i,A_0$ are even. Their parts outside the fixed set of primes through $Y$ have logarithm $o(\log n)$. Indeed each of their unmarked large factors counts toward $M$, and at most $k$ other occurrences are marked at bases with $\log p=o(\log n)$. Coefficient sizes are $O(n)$.

It suffices to eliminate the variables $p_i$ with these fixed row exponents. Choose positive integer weights $w_i$ satisfying
$$
\sum_j m_{ij}w_j<d_i w_i\quad(1\le i\le h).
$$
For existence take the vector of real logarithms $\log p_i$ from **one** member of the subsequence. The strict inequalities hold there because $(p_i^{d_i}+1)/A_i<p_i^{d_i}$. Rational approximation inside the open set of inequalities, then multiplication by a common denominator, gives fixed integer weights valid for the entire sequence.

Use formal variables $u_i$ for the odd primes and $a_i$ for the coefficients. Replace any factor $u_i^{d_i}$ in a monomial by $a_i\prod_j u_j^{m_{ij}}-1$. On each branch the weight in the $u$ variables strictly decreases, so the reductions terminate. Prescribing the least available index makes the resulting polynomials depend only on the fixed exponents and weights. The remaining monomials are among $\mathcal B=\{u^t:0\le t_i<d_i\}$, of size $N=\prod_i d_i$; this includes the constant monomial when $h=0$.

Multiply each monomial in $\mathcal B$ by $u^b$, reduce it, and use its coefficients as one row of an $N$-square matrix $L$ with entries in $\mathbb Z[a_1,\ldots,a_h]$. At $u_i=p_i,a_i=A_i$, all replacements are equalities. The resulting vector of monomial values $v$ has a coordinate equal to one and satisfies $A_0 L v=(X+1)v$. Hence
$$
0=\det((X+1)I-A_0L)
=(X+1)^N+\sum_{j<N} A_0^{N-j} H_j(A_1,\ldots,A_h)(X+1)^j
$$
for fixed integral polynomials $H_j$. Independence of the reduced monomials is unnecessary. The determinant expansion itself gives the polynomials and the indicated powers of $A_0$. In the empty-variable case $L=(1)$. [Lean reduction and determinant lemmas](row_elimination.lean)

## The two odd terms that must cancel

Expand this identity into its individual signed monomials, keeping the binomial expansion of $(X+1)^N$ separate and dropping zero terms. The list has bounded length and fixed integer multipliers. Each term has size $\exp(O(\log n))$ and its part outside the primes through $Y$ has logarithm $o(\log n)$. All terms from the sum over $j<N$ are even because $A_0$ is even.

Choose a minimal vanishing subcollection containing $X^N$. It has no vanishing nonempty proper subsum, since either such a subsum or its complement would give a smaller vanishing subcollection containing $X^N$. Parity forces a second odd term in the subcollection. It must come from the leading binomial and has the form $\binom Ni X^i$ for some $0\le i<N$. After division by the common gcd, the largest absolute coordinate $H$ is at least the ratio $X^{N-i}/\binom Ni$. In particular $\log H\gg\log n$. Division by the gcd can only decrease the product of the parts outside the fixed primes. This product is therefore $\exp(o(\log n))\le H^{1/2}$ for large $n$.

Evertse's integer corollary gives only finitely many primitive nondegenerate zero sums with that inequality in each fixed dimension. There are only finitely many dimensions here. This contradicts $H\to\infty$ and proves the theorem. The source of the finiteness step is Evertse's Corollary 1, applied with $c=1,d=1/2$. [Evertse, *On sums of S-units and linear recurrences*, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf)

The determinant argument extends the earlier cancellation argument for simple primes to cycles and repeated primes. It needs the number of deleted occurrences $k$ fixed. A uniform contradiction when this number and the remaining product can both grow would be needed to deduce finiteness of all unitary perfect numbers from this approach. [Earlier simple-prime argument](nonseed_forests.md)

The case in which $m/B$ has at most two distinct prime divisors admits the exact classification $6,60,90,87360$. [Two-base classification and reciprocal estimate](two_residual_bases.md)
