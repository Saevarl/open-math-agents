# The contribution of odd primes outside the binary successor

Let $n$ be unitary perfect, $a=v_2(n)$ and $B=2^a+1$. A seed is an odd prime divisor of $B$. A simple prime has exponent one in $n$. Each prime power $p^{e_p}$ exactly dividing $n$ contributes a factor $p^{e_p}+1$, called its row, to the identity $\prod_{p\mid n}(p^{e_p}+1)=2n$.

**Finiteness for prescribed repeated bases.** Fix a finite set of odd primes $R$ and an integer $T$. There is an effectively computable upper bound on every $n$ for which all repeated odd primes belong to $R$ and at most $T$ simple odd primes are nonseeds. This permits all the exponents to vary simultaneously. When at most one odd prime repeats, the same conclusion holds with no requirement to prescribe its base.

**A lower bound on the remaining product.** Fix $Y\ge3$ and $T\ge0$. From any unitary perfect number remove its binary component, every odd component with base at most $Y$, every simple seed, and *any* set $U$ of at most $T$ additional simple odd primes. Write $M$ for the product that remains. Then

$$
\log n\le 4\cdot2^{2T+1}(2^{T+1}+1)\log M+O_{Y,T}(1).
$$

The second statement allows arbitrary repeated bases, exponents and numbers of nonseeds. In particular, if all repeated bases are at most $Y$, even after deleting the largest $T$ simple nonseeds, the other simple nonseeds above $Y$ must carry a positive fraction of $\log n$ as $n$ grows. The additive constant in the second statement is ineffective.

## An effective bound for one repeated exponent

Use the actual set of repeated odd bases, one of finitely many subsets of $R$. For a repeated component $r^e$, follow every odd simple factor of its row. From every simple prime $x$ reached, follow the odd simple factors of $x+1$. Each simple odd prime occurs exactly once across the full product of rows, with multiplicity one. Its supplier is therefore unique, and none reached from an odd row can be a seed. The simple primes decrease along each path, including the first step from $r^e$. Write $F$ for the simple primes reached, let $k=|F|$, and list them as $x_1<\cdots<x_k$. In particular $k\le T$ under the finiteness hypothesis.

Every simple prime in the denominators of this block cancels, and all uncancelled numerator factors have base 2 or belong to $R$. Its ratio is

$$
P=(1+r^{-e})\prod_{x\in F}(1+1/x)
  =2^W\prod_{s\in R}s^{v_s}/r^e,\qquad 1<P<2 .
$$

Here $v_s\ge0$ and $W\ge0$; the upper bound is strict since the binary component lies outside the block. Thus each exponent in the rational product on the right is $O_R(e)$, even when other repeated exponents elsewhere in $n$ are larger. Lean checks cancellation, uniqueness of the supplier, disjointness of blocks at distinct roots, exclusion of seeds, and both strict inequalities. [Lean proof](nonseed_forest.lean)

For $1\le j\le k+1$ put $\alpha_j=\prod_{i<j}x_i/(x_i+1)$ and $H_j=\max(1,\sum_{i<j}\log(x_i+1))$. The rational number $\Gamma_j=P\alpha_j-1$ is positive. For $j\le k$ the product remaining in $1+\Gamma_j$ is less than two and has at most $k+1$ factors, each of form $1+1/y$ with $y\ge x_j$. Since $u-1\le u\log u$ for $u\ge1$, we have $\Gamma_j\le2(k+1)/x_j$. The last remainder is exactly $\Gamma_{k+1}=r^{-e}$.

Apply Matveev's bound to the positive rational bases $2$, the members of $R$, and $\alpha_j$, dropping bases equal to one and zero coefficients. A fixed constant $C_R$ absorbs the heights of the fixed bases and the constant factor in the exponent bound. The logarithmic height of $\alpha_j$ is at most $H_j$. Thus

$$
-\log\Gamma_j\le C_R(1+\log(2e))H_j.
$$

It follows successively that $H_{j+1}\le D H_j$ with $D=C_R(1+\log(2e))+\log(3(k+1))+1$. At the last remainder this gives $e\log r\le D^{k+1}$. Since $H_1=1$, this is an effective upper bound on $e$ at fixed $R,k$. It depends only on this root's own descendants. The logarithmic lower bound does not require multiplicative independence. [Matveev, 2000](https://www.mathnet.ru/eng/im314) [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/2006/163-3/p05)

Bounding each repeated exponent bounds the total odd exponent excess $E$. There are at most $T+|R|$ odd nonseeds. Hence $\omega(n)\le2(T+|R|)+E+2$, and the component bound with empty prefix effectively bounds $n$. For a single repeated odd base and $a\ge38$, the prior reciprocal-sum bound puts that base below $2^{39}$. For $a<38$ the binary valuation gives $\omega(n)\le a+2$ directly. These observations remove the prescribed-base condition in the single-repeated-base case. [Counting primes](nonseed_count.md) [Effective component bound](component_size.lean) [Reciprocal-sum estimate](divisor_paths.md)

## How many large nonseeds are necessary at fixed repeated bases

Let $h=|R|$. For fixed $0<\delta<1/(h+3)$, every family with repeated bases in $R$ satisfies, as $a\to\infty$,

$$
t_{2^{a^\delta}}\ge(1-(h+3)\delta-o(1))\frac{\log a}{\log\log a},
$$

where $t_Y$ counts distinct odd nonseeds above $Y$. In particular the total number of nonseeds is at least $(1-o(1))\log a/\log\log a$ even with unrestricted exponents. This follows by choosing arbitrarily small fixed $\delta$. The case with no repeated odd component already has bounded $a$ by the reciprocal-sum estimate. The same bound for $h=1$ holds when the single repeated base is unspecified, since it ranges over a finite set.

Here are details for the growing cutoff. Put $Y=\lfloor2^{a^\delta}\rfloor$ and let $e$ be the largest odd exponent, occurring at a repeated $r\in R$. We may assume $t_Y\le \log a/\log\log a$, since the other case already meets the claim. In the reduced-denominator inequality $H_*=1+2t_Y$ once $Y>\max R$. Also $b\le O_R(1+\log Y+e)$ since there are at most $\log_2(Y+1)$ small pure primes. Substitution gives $a\le a^{o(1)} (a^{2\delta}+e a^\delta)$. Hence $\log e\ge(1-\delta-o(1))\log a$. [Reduced-denominator inequality](nonseed_count.md)

In the forest of $r$ first remove all simple factors $x\le Y$ by multiplying the block ratio by their inverse ratios. The reduced height of this initial inverse product is at most $O_R((1+\log Y)^{h+2})$. Indeed, whenever such an $x$ has an odd simple child in $x+1$, that child also belongs to this prefix. Choose one per such $x$. Uniqueness of the supplier makes the choices distinct, so at least that many denominator factors cancel in the prefix abundancy product. Each remaining possible denominator factor is at most $Y$, and their number is at most the number of vertices having no simple child. Each such vertex satisfies $x+1=2^w\prod_{s\in R}s^{u_s}\le Y+1$. There are at most $(1+\lfloor\log_2(Y+1)\rfloor)^{h+1}$ possible exponent vectors. Finally the prefix product is less than two, bounding its reduced numerator by twice its reduced denominator.

Run the logarithmic argument on the remaining $k\le t_Y$ large factors, starting at this reduced height (or one if it is smaller). Multiplying by an inverse ratio increases the height by at most $\log(x+1)$. Thus $e\log r\le O_R((1+\log Y)^{h+2})D^{k+1}$. Write $u=\log e$. Here $\log D\le\log u+O_R(1)$ since $k=O(\log a)$ and $u\gg\log a$. It follows that

$$
k+1\ge\frac{u-(h+2)\delta\log a-O_R(1)}{\log u+O_R(1)}.
$$

For sufficiently large $a$ the right side (with fixed upper bound constant in the denominator) is increasing in $u$ throughout $u\ge(1-\delta-o(1))\log a$. Inserting that lower bound gives the assertion.

## A bound after deleting any fixed number of simple nonseeds

We may take every member of $U$ above $Y$ and outside the seeds. Fix a repeated base $r\le Y$. Starting at $r^{e_r}+1$, follow only factors belonging to $U$, and expand each such factor $x$ as $(x+1)-1$. Every $x\in U$ occurs in exactly one supplier row over the whole identity. Each non-root step decreases the prime, so the resulting finite trees are disjoint even across distinct roots $r$. In each row keep the factors at primes through $Y$, and call the product of factors at other primes outside $U$ its cofactor. Such a cofactor cannot contain a simple seed, since the binary row already supplies it. If $M_r$ is the product of all these cofactors in the tree of $r$, then $\prod_r M_r\mid M$. This divisibility counts large repeated prime factors with their multiplicity, using that the product of all the selected rows divides $2n$.

Distributing the substitutions writes $r^{e_r}+1$ as at most $2^{|U|}$ signed monomials. Indeed a subtree rooted at $x\in U$ contributes the subtracted unit term and the product of the child expansions multiplied by its row coefficient. Induction bounds its term count by $2^{\#\text{vertices in the subtree}}$. Each individual monomial uses each row coefficient at most once. Its part at primes above $Y$ therefore divides $M_r$, and every monomial is even because it retains the root's even coefficient.

Adjoin the two odd terms $-r^{e_r},-1$. Choose an inclusion-minimal vanishing subcollection containing $-r^{e_r}$. Parity forces it to contain $-1$. It has no proper nonempty vanishing subsum, since either that subsum or its complement would be a smaller one containing $-r^{e_r}$. Its coordinates have gcd one. For an integer $z\ne0$ write $[z]_{>Y}$ for the product of its prime-power factors above $Y$ in absolute value. The chosen signed coordinates satisfy

$$
\prod_i [z_i]_{>Y}\le M_r^{2^T},\qquad \max_i|z_i|\ge r^{e_r}.
$$

Apply Evertse's Corollary 1 to rational integers, fixed finite primes through $Y$, exponent $1/2$ and constant 1. For each of the finitely many possible dimensions it gives finitely many primitive nondegenerate tuples with $\prod_i[z_i]_{>Y}\le(\max_i|z_i|)^{1/2}$. Outside these exceptions $r^{e_r}<M_r^{2^{T+1}}$, and the exceptions have bounded height in terms of $Y,T$. Multiplying over all repeated $r\le Y$ gives

$$
\prod_{r\le Y,\ e_r\ge2}r^{e_r}\ll_{Y,T}M^{2^{T+1}} .
$$

This application needs the corollary allowing factors outside the finite set of primes. [Evertse, *On sums of S-units and linear recurrences*, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf)

Let $K$ be the product of all repeated odd prime powers and all simple odd nonseeds outside $U$. The small simple primes cost at most the primorial of $Y$, so $K\ll_{Y,T}M^{2^{T+1}+1}$. Set aside the components in $K$ and all simple seeds $s$ whose row is divisible by no prime in $U$. For these seeds put $d_s=\operatorname{oddpart}(s+1)$. Their product divides $K$ by the valuation identity and uniqueness of the simple seed supply. The binary weight of a seed is at most two. Thus if $d_s>1$ then $s<4d_s\le d_s^3$. The only possible pure simple seed is 3. The product $D$ of set-aside components consequently satisfies $D\le3K^4$. Each omitted simple seed spends a different member of $U$, so at most $h\le 1+2T$ components remain, including $2^a$. The bound $n\le(2hD)^{2^h}$ now yields the displayed inequality. [Seed valuation lemma](seed_primes.lean) [Lean component bound](component_size.lean)

With at most one nonseed above 61 the examples are exactly $6,60,90,87360$ if there is at most one repeated odd base, or if every repeated odd base is at most 61. The same conclusion holds for $a\le195$ without restrictions on the repeated bases. [Bounded binary exponent and small repeated primes](one_nonseed_bounded_binary.md) There is also a restriction on the divisibility paths leading to a large nonseed that permits arbitrarily many repeated odd bases. [Exact classification](one_large_nonseed.md) [Binary weight outside seed-successor paths](seed_successor_weight.md)

There is a further finiteness criterion for one large nonseed when the total number of large-prime occurrences beyond those already in the binary successor is bounded. It permits moving repeated bases and unrestricted small exponents. [Seed multiplicities and the gcd estimate](seed_multiplicities.md)

Gemini Neon supplied the repeated-row cancellation and logarithmic argument, and the idea of using parity in an expanded equation of units. Saevarl's Codex solver verified the block identities, derived the bound with cofactors from Evertse's corollary, and derived the lower bound for the product after deletions. The applications of the two published Diophantine results are written proofs. The unrestricted finiteness question remains open in this work.
