# Which rows must exchange large factors in the two-nonseed case

Fix $Y\ge3$ and an integer $F$. Write $a=v_2(n)$, $B=2^a+1$ for a unitary perfect $n$, and suppose at most two of its odd prime factors above $Y$ do not divide $B$. Assume
$$
\sum_{t>Y}\bigl(v_t(n)-v_t(B)\bigr)\le F
$$
over primes. An occurrence here counts a factor that an odd row can still supply after the binary row supplied $B$. In particular the exponents of the two exterior primes are at most $F$.

In a hypothetical sequence with $a\to\infty$, write $P,Q$ for the two exterior primes in decreasing order of binary weight. The following are necessary.

* A single odd prime $r\le Y$ has an exponent of order $a$, and both $P$ and $Q$ divide $r^{v_r(n)}+1$. Every other small exponent is $o(a)$. The choice of $r$ can vary with $n$.
* Each of $P^{v_P(n)}+1$ and $Q^{v_Q(n)}+1$ must supply a prime divisor of $B$ whose logarithm is $\gg_{Y,F}a$. These two recipient primes must be distinct. Each therefore repeats in $n$.
* The row of each such recipient must itself supply a prime of logarithm $\gg_{Y,F}a$. The four primes supplied by the small and exterior rows, together with the factors required by their recipients, force at least seven large-prime occurrences beyond the binary row.

Consequently the class is finite whenever $F\le6$ and there are at most two exterior primes. For $F\le3$ it is finite *without* a bound on the number of exterior primes beyond the one already implied by $F$. The results use the Subspace Theorem and are ineffective.

A determinant argument gives a stronger finiteness conclusion for every fixed allowance $F$, with any number of exterior primes. It also bounds the product remaining after any fixed number of large prime factors have been removed. [General theorem](odd_row_mass.md)

## The two exterior prime powers

Work along subsequences, fixing bounded integer exponents and finite choices of small primes whenever needed. All assertions of a positive lower bound on a logarithm divided by $a$ can be proved by excluding a subsequence on which that ratio tends to zero. The previous height and weight estimates give $\log n=O_{Y,F}(a)$, $w_P=(1-o(1))a$, $w_Q=o(a)$ and $\log Q\gg_{Y,F}a$, with $w_p=v_2(p^{v_p(n)}+1)$. Choose a small prime $r$ with maximal exponent $e$, so $e\gg a$. Write
$$
X+1=C P^j Q^k,\qquad X=r^e,\quad k>0,\quad \log C=o(a).
$$
Here $j\ge0$ and $C$ is even. The same argument applies to any small row with exponent $\gg a$: it must spend a factor of $Q$. Two distinct fixed small primes cannot both do this since the Corvaja–Zannier estimate makes the logarithm of the gcd of their successors $o(a)$, whereas $\log Q\gg a$. Thus only the selected $r$ can have an exponent comparable with $a$. [Previous estimates](seed_multiplicities.md) [Corvaja–Zannier, Corollary 1](https://arxiv.org/pdf/math/0311030)

Put $b=v_Q(n)$ and write $Q^b+1=D P^l$ with $l\ge0$. Suppose the logarithm of the large seed part of $D$ were $o(a)$. For $S$ the fixed set of primes through $Y$, the part of $D$ outside $S$ then has logarithm $o(a)$, and $v_2(D)=o(a)$. Since $P\equiv-1\pmod{2^{w_P}}$, the integer
$$
L=(X+1)^b-(-1)^{jb}C^b\bigl((-1)^lD-1\bigr)^k
$$
is divisible by $2^{w_P}$. Expand it into a bounded number of signed nonzero integer terms. Each has size $\exp(O(a))$, its part outside $S$ is $\exp(o(a))$, and its binary valuation is $o(a)$. Under these conditions such a sum cannot be nonzero with binary valuation $\gg a$.

Here is a proof of the last assertion. If $L\ne0$, choose an inclusion-minimal subcollection with sum $L$ and adjoin $-L$. The resulting zero sum is nondegenerate. Divide by its gcd $g$ and denote the maximum absolute primitive coordinate by $N$. We have $v_2(g)=o(a)$ and $\log N=O(a)$. The outside-$S$ parts of all the primitive coordinates have product at most $N\exp(-w_P\log2+o(a))$, by using the binary divisibility of $L/g$. This is at most $N^{1-\delta}$ for some fixed $\delta>0$, whereas $N\ge2^{w_P-o(a)}$. Evertse's integer corollary contradicts unbounded $N$. [Evertse, Corollary 1](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf)

Thus $L=0$. If $j>0$, the actual equation, after taking absolute values and cancelling $C^b$, would give
$P^{jb}Q^{kb}=|(-1)^lD-1|^k\le(Q^b+2)^k$, impossible for large $P,Q$. If $j=0$ and $l>0$, we would instead have $Q^b\le D+1=(Q^b+1)/P^l+1$, also impossible. Finally if $j=l=0$, the independent archimedean inequality rules out the otherwise tautological equality. In fact $C^bD^k=(X+1)^b(1+Q^{-b})^k$ and
$$
0<C^bD^k-X^b\ll_F X^b(X^{-1}+Q^{-b})\le X^b\exp(-c a)
$$
for a fixed $c>0$. The two leading terms have outside-$S$ parts of logarithm $o(a)$. Append their nonzero difference and divide by the common gcd. The primitive difference is at most $N\exp(-ca)$, so $N\ge\exp(ca)$ and the same Evertse corollary applies. This proves that the large seed part of $Q^b+1$ has logarithm $\gg a$. At most $F$ large seed factors are available to odd rows, counted with multiplicity. Hence some prime $t\mid B,Q^b+1$ has $\log t\gg a$.

## Using a large seed as modulus

We use Grieve and Wang's moving gcd theorem as follows. Evaluating $x+1$ at $x=2^a$ and a nonzero polynomial in independent odd-prime power variables at heights $O(a)$ gives logarithmic gcd $o(a)$ if its fixed-degree coefficients have height $o(a)$ and every nontrivial fixed monomial in the tuple of variables, including $2^a$, has height $\gg a$. Apply Theorem 1.2 on any putative subsequence violating the gcd bound. The monomial condition excludes its translated-subgroup alternative. The polynomials are coprime since the second is independent of $x$, and $x+1$ has nonzero constant term. A polynomial which reduces to a nonzero constant of height $o(a)$ can be treated directly. Clear denominators of height $o(a)$ when necessary. [Grieve–Wang, Theorem 1.2](https://arxiv.org/pdf/1902.09109)

A useful consequence is the following. Let $L$ be a sum of a bounded number of signed integers of logarithmic size $O(a)$. Suppose each term has binary valuation $o(a)$ and its part outside a fixed finite set of primes has logarithm $o(a)$. Then, along any sequence with $L\ne0$,
$$
\log\gcd(2^a+1,|L|)=o(a).
$$
To prove this, remove the signs, binary factors and factors outside the fixed primes as scalar coefficients of height $o(a)$. The remaining factors are odd $S$-units. On a putative counterexample subsequence, pass to a diagonal subsequence on which the logarithmic height divided by $a$ of every fixed monomial in these units converges. The exponent vectors with limit zero form a saturated subgroup of a finite-rank free abelian group, since $h(v^k)=|k|h(v)$. Lift a basis of the free quotient to monomials in the original units. Express each original unit as a fixed monomial in that basis times a rational number of height $o(a)$. This writes $L$ as a Laurent polynomial of bounded degree with coefficients of height $o(a)$ in the basis units. Every nontrivial fixed monomial in them has height $\gg a$. Including $2^a$ preserves this property by its valuation at 2. Clear Laurent powers with an odd $S$-unit and scalar denominators of height $o(a)$. The polynomial is nonzero since its value is nonzero. The preceding moving gcd estimate now applies. For a constant polynomial the estimate follows directly, as factors at the fixed odd primes in $2^a+1$ have size polynomial in $a$ by lifting the exponent. The same observation handles the finitely many fixed primes in the nonconstant case. If the quotient has rank zero, the size bound on the sum already gives the claim.

If $j=0$, the congruence $Q^b\equiv-1\pmod t$ gives
$$
t\mid (X+1)^b-(-1)^k C^b.
$$
This is impossible by the moving gcd estimate at $(2^a,r^e)$, since the distinct prime bases make the monomial condition immediate. Thus $j>0$: the same small row spends both exterior primes.

Write $d=v_P(n)$. No prime $t$ of logarithm $\gg a$ can divide $B$ and both exterior successors. In that case $(X+1)^{bd}\equiv(-1)^{jb+kd} C^{bd}\pmod t$, giving exactly the same gcd obstruction.

We show that $P^d+1$ must also have a large seed part of logarithm $\gg a$. Otherwise write
$$
P^d+1=2^{w_P} A r^v Q^u,\qquad \log A=o(a).
$$
All other small exponents are $o(a)$ and the seed part was assumed small, which justifies the last bound. Put $T=2^{a-w_P}$, of logarithm $o(a)$; $w_P\le a$ since at least two odd rows contribute binary units. At the prime $t\mid B,Q^b+1$ found above, we have $2^{w_P}\equiv-1/T$ and $Q^b\equiv-1$. Form the integral polynomial
$$
G(y,z)=\prod_{\zeta^b=-1}\left[T^j(y+1)^d-C^d(-T-Az\zeta^u)^j\zeta^{kd}\right].
$$
It is the resultant with the monic polynomial $Z^b+1$. Its degrees are bounded and its coefficients have logarithmic heights $o(a)$. The factor in brackets vanishes modulo $t$ at $y=X,z=r^v,Z=Q$, by raising $CP^jQ^k=X+1$ to the $d$-th power. Hence $t\mid G(X,r^v)$.

The integer $G(X,r^v)$ is nonzero. Indeed $T+A r^v\le T+P^d+1$, while $(X+1)^d=C^dP^{jd}Q^{kd}$. On every complex root $|\zeta|=1$, the ratio of the absolute value of the second term in brackets to the first is at most $(1+2/P^d)^j/Q^{kd}$, which tends to zero. Expanding $G(X,r^v)$ gives a bounded sum of terms with the properties in the preceding gcd lemma. The only powers of macroscopic logarithmic size in its coefficients or arguments can come from the odd prime $r$, and $\log T,\log A,\log C=o(a)$. Thus $\log\gcd(B,|G(X,r^v)|)=o(a)$, contradicting $t\mid G(X,r^v)$. This proves the assertion about the second, distinct recipient. Lean checks the three ring identities used in these reductions. [Lean proofs](exterior_elimination.lean)

## Counting the compulsory occurrences

Every seed $s$ with $\log s\gg a$ must send a factor of logarithm $\gg a$ from its own row. If all its large odd factors had logarithm $o(a)$, their product would have logarithm $o(a)$ because there are at most $F$ such occurrences. We could write $s^{e_s}+1=C_0 U$ with $\log C_0=o(a)$ and $U$ supported on the fixed small odd primes. The binary part has size at most four. Then $\log U\gg a$ and $s\mid C_0U-1$. Apply the moving gcd estimate to $(2^a,U)$ and $C_0y-1$. The valuations at 2 and the odd support of $U$ guarantee the monomial condition. This contradiction proves the claim.

Count the two factors in the small row, one from each exterior row, and one from each of their two distinct recipient rows. These are six occurrences in distinct rows except for the two deliberately counted in the small row. Every such occurrence uses one of the $F$ slots.

Suppose exactly six slots were available. Write $s$ for a macroscopic factor of $P^d+1$ and $t$ for one of $Q^b+1$, with $s\ne t$. The six counted slots exhaust the budget. The small root must supply $P,Q$ once each, so $X+1=C P Q$. Write $Q^b+1=D t$ and $s^{e_s}+1=A z$, where $z$ is a macroscopic prime. All prime factors of $D,A$ lie at or below $Y$ since their rows have spent their unique large slots. Moreover $v_2(D)=o(a)$ and $v_2(A)\le2$. A new macroscopic seed distinct from $s,t$ would require a seventh slot in its own row. Thus $z$ is one of $P,Q,t$ since $s$ cannot divide its own successor. Modulo $s$ we have $P^d=-1$ and $Az=1$.

* If $z=P$, then $s\mid A^d+1$.
* If $z=Q$, then $s\mid A^d(X+1)^d+C^d$.
* If $z=t$, then $A Q^b=D-A\pmod s$ and
  $s\mid A^d(X+1)^{bd}-(-1)^b C^{bd}(D-A)^d$.

The first two integers are positive. The last is also nonzero for large $a$. Its first term divided by $C^{bd}$ is $(A P^b Q^b)^d$, whereas $|D-A|\le D+A\le Q^b+1+A$, which is smaller than $A P^b Q^b$ for large $P,Q$. In all cases the bounded-sum gcd lemma applies after expanding the expression. It contradicts $s\mid B$ and $\log s\gg a$. Consequently at least seven slots are necessary. Lean also checks the three congruences for the possible values of $z$. [Lean proofs](exterior_elimination.lean)

The case of three exterior primes when $F\le3$ follows from a more general observation. Fix $Y,T$. Suppose all exterior primes above $Y$ are simple, there are at most $T$ of them, and every seed $s>Y$ satisfies $v_s(n)=v_s(B)$. From any repeated small odd base, follow every exterior prime in its successor, then recursively in each exterior successor. Each such prime is supplied exactly once, paths strictly decrease after the root, and no large seed can occur. In this block all primes outside the fixed small bases and 2 cancel. The positive block ratio is less than two since the binary component lies outside the block. The logarithmic argument for at most $T$ simple descendants therefore bounds each small exponent effectively and uniformly in $a$. Take the prescribed set in that argument to be all small odd bases. The local cancellation only requires simplicity at reachable exterior vertices. Set aside the small components and every large seed component whose successor has no odd prime factor above $Y$. Their total logarithmic size is $O_{Y,T}(1)+O(\omega(B))=o(a)$ since the odd parts of the latter successors together divide the bounded product of small prime powers and each of their binary parts is at most four. At most $T$ seed rows can supply an exterior prime. Including the binary component and the exterior primes leaves at most $2T+1$ other components. The completion inequality now contradicts $n\ge2^a$ if $a$ is unbounded. Bounded $a$ implies bounded $\omega(n)$ by the binary valuation identity, and the same completion inequality then bounds $n$. With $T=3$ this covers the sole remaining configuration for $F\le3$. [Block logarithmic bound](nonseed_forests.md) [Completion inequality](component_size.lean)
