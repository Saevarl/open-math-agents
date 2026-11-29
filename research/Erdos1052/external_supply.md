# External supply to the raised prime powers of a unitary perfect number

Let $n$ be unitary perfect, $a=v_2(n)$, $B=2^a+1$ and $e_p=v_p(n)$. The odd primes dividing $B$ are the seeds. A prime $r$ is raised if $e_r>\max(1,v_r(B))$. Write $J$ for the set of raised bases and assume it is nonempty. Their excess product is $C=\prod_{r\in J}r^{e_r-\max(1,v_r(B))}$. [Successor identity and definitions](raised_forest.md)

For fixed $a$ and $J$ one can compute an odd integer $D$ from the seed factorization before specifying any raised exponent. The product of all components belonging to the raised trees is at most $(2ID)^{2^I}$, where $I=1+\lfloor\log_2D\rfloor$. In particular, bounded external supply gives only finitely many possible raised trees, even if the binary exponent and the set of raised bases initially range freely. If $a$ is odd, the number of odd prime factors of $D$, counted with multiplicity, satisfies
$$
                \Omega(D)\ge 2^{\omega(a)}-2\omega(a)-1.
$$

For $1\le a\le195$ the only unitary perfect numbers with $|J|=1$ are $90$ and $146361946186458562560000$. The exponent at the raised base ranges over all positive possibilities in this calculation. With $J$ empty the known classification adds $6,60,87360$. [Empty raised set](squarefree_quotient.md) [Exact computation](external_supply.py)

## Cutting the successor forest

The vertices are full odd components $x=p^{e_p}$. Keep the edge from $x$ to each unraised odd prime $q$ dividing $x+1$. The odd successor identity gives $\prod_x(x+1)=2^{a+1}n/(2^aB)$. Consequently every retained target is a simple nonseed, occurs just once in the product, and is smaller than its source. Every simple nonseed outside $J$ has exactly one incoming edge. The graph is a forest rooted at the unraised seed components and the raised components. The latter include both raised seeds and raised nonseeds. [Forest construction](squarefree_quotient.md)

For any nonempty $S\subseteq J$ let $T$ be the union of the trees rooted at $r^{e_r}$ for $r\in S$. Put $m=\prod_{x\in T}x$ and $I_T=\sum_{x\in T}v_2(x+1)$. Define
$$
 D_S=\prod_{r\in S}r^{e_r-\sum_{x\in T}v_r(x+1)},\qquad
 H_S=\prod_{r\in J\setminus S}r^{\sum_{x\in T}v_r(x+1)}.
$$
The exponents of $D_S$ count supplies from $B$ and from outside $T$. Each retained edge contributes a simple prime which cancels with its target. The only uncancelled odd denominators come from the roots. This proves
$$
               1<\frac{\sigma^*(m)}m
                 =\frac{2^{I_T}H_S}{D_S}<2.
$$
The upper bound follows because the product over all odd components equals $2^{a+1}/B<2$. Each vertex uses at least one unit of $I_T$. Therefore $1\le|T|\le I_T$ and $2^{I_T-1}H_S<D_S$. For $S=J$, put $D=D_J$ and $I=I_J$. Then $H_J=1$ and $2^{I-1}<D<2^I$.

To find $D$, start the complementary forest $F$ at every unraised seed $p$ with component $p^{v_p(B)}$. Factor each successor and follow all its odd factors until a raised base is reached. A repeated demand outside $J$, including a demand for a seed outside $J$, rules out the proposed $a,J$. After the seed roots the retained components are simple and strictly decrease down each edge. The external exponent at $r$ is $v_r(B)+\sum_{x\in F}v_r(x+1)$. If $W=\sum_{x\in F}v_2(x+1)$, then $a+1-W$ must equal the bit length of $D$. This test uses only $a$ and $J$.

## Bounding the entire cut from its denominator

Write $A=2^{I_T}H_S$ and $D'=D_S$, so $D'<A<2D'$. Sort the components in $T$. For a proper prefix let $N$ be the product of its components and $E$ the product of their successors. The remaining inverse abundancy is $D'E/(AN)<1$. Since $AN-D'E$ is a positive integer, the remaining loss is at least $1/(AN)$. If $y$ is the smallest remaining component, the same loss is at most $I_T/(y+1)$ by the product inequality $1-\prod(1-u_i)\le\sum u_i$. Hence
$$
                 y+1\le I_T A N < 2I_T D'N.
$$
With $L=2I_TD'$ every step replaces $N$ by a value less than $LN^2$. Starting at one and using at most $I_T$ components gives $m\le L^{2^{I_T}-1}$ and $\max T<L^{2^{I_T-1}}$. For a singleton $S=\{r\}$ with $D_S=r^K$, this gives an explicit bound on the raised exponent in terms of the incoming supply, regardless of the other raised bases. In particular $K\ge1$ and
$$
                   e_r<r^K\log_r(2I_T r^K).
$$
For all roots together, bounded $D$ bounds both their number and all their components. Lean verifies the slightly looser product bound $m\le(2I_TD')^{2^{I_T}}$ for any sorted list satisfying the cut equation and length constraint. Its checked proof takes those constraints as hypotheses. [Lean product bound](component_size.lean)

## Counting external factors for odd binary exponents

Let $M$ be the seeds $p\equiv3\pmod4$ for which $v_p(B)$ is odd. The squarefree-divisor count gives $2^{\omega(a)}\le |M|+2\omega(a)$. Each $p\in M$ is three modulo eight. Every raised $p\in M$ spends one occurrence from the seed portion of $D$. Among the unraised members, set aside $p=3$ if present. Each remaining $p$ is a root of $F$, has odd full exponent, and satisfies $v_2(p^{e_p}+1)=2$. [Squarefree-divisor proof and quadratic residues](squarefree_exponent_layers.md)

When $p\equiv2\pmod3$, this successor supplies a three. Since three is a seed at odd $a$, every such demand forces three to be raised and contributes to $D$. When $p\equiv1\pmod3$, the odd part $(p^{e_p}+1)/4$ is two modulo three and has a prime divisor $q\equiv2\pmod3$. If $q$ is raised this occurrence contributes to $D$. Otherwise $q$ is a simple nonseed in the same complementary tree, and $q+1$ supplies a three to $D$. Distinct starting seeds are roots of disjoint trees. All charges are distinct occurrences, and those coming from successors are disjoint from the initial seed charges. Hence $|M|\le1+\Omega(D)$. In fact the successor charges use only the factors of $D$ at three and at primes two modulo three.

This proves the stated inequality. Combined with the usual second-moment estimate for $\omega(a)$ it gives $\log D\ge(\log X)^{\log 2-\epsilon}$ for all but $o(X)$ odd exponents up to $X$ which could support a solution, for each fixed $\epsilon>0$ and sufficiently large $X$. Here the exceptional set is counted among all odd exponents. [Density estimate](squarefree_exponent_layers.md)

## A gap for external supply just below a power of two

Put $H_D=\sum_{p\mid D}1/p$. For every unitary perfect number with nonempty raised support,
$$
             H_D>2^{-39}\qquad\text{or}\qquad
             (2^I-D)/D>2^{-40}.
$$
Thus even an arbitrarily large set of raised primes inside $m$ cannot by itself produce a supply $D$ very close below $2^I$ when the primes actually delivering external supply have small reciprocal sum.

Suppose both inequalities fail. Every prime of $D$ is at least $L=2^{39}$. Since $D>1$ and $a\ge I-1$, this implies $a\ge39$. The inverse abundancy of the odd complementary forest is
$$
 P_F=\frac{2^{I-1}}D(1+2^{-a})
    =\tfrac12(1+(2^I-D)/D)(1+2^{-a}).
$$
Consequently $1/2<P_F<(1+2^{-38})/2$, as $(1+2^{-39})(1+2^{-40})<1+2^{-38}$.

Apply the uniform reciprocal-gap enumeration to this complementary forest, allowing the primes of $D$ in its successors. Every other odd target is simple, unique and smaller than its supplier. The total inverse-product loss from new leaves with some prime of $D$ in their successors is at most $2H_D/(1-H_D)$. The pure Mersenne leaves and the paths meeting already selected simple targets have the same dyadic bounds used in that enumeration. With $T=2^{38}$ every visited state proves its prefix is above $(1+1/T)/2$ and that another component would have to lie below $2L-1$. Through that bound its successor cannot contain a prime of $D$. The candidate and coprimality tests therefore cover every possible next component of the complement. The known 523-state exhaustion gives a contradiction. This use of the finite certificate depends only on these path conditions and the displayed interval for $P_F$. [Path estimates and numerical inequalities](raised_forest.md) [Lean exhaustion](raised_gap.lean)

In particular, if $D=2^k-b$ with $0<b$ and $2^k>(2^{40}+1)b$, then $H_D>2^{-39}$. The cut with $D\le125$ has also been completely classified for arbitrary binary exponent and raised support. [Classification and replacement of the raised trees](small_external_supply.md)

## Computation through binary exponent 195

For odd $a$ check $r=3,5$. For even $a$ check $r=3,5,11,17,19,23,41,53,257,641$. The restrictions on $r$ apply for every positive exponent in $C=r^j$. Of 1,166 pairs $(a,r)$, exactly 28 pass the cut test. All have $a\le23$. The fixed-exponent completion search visits 134,660 states on these pairs. For each of the two answers the checker factors $n$, evaluates $\prod_{p\mid n}(p^{v_p(n)}+1)=2n$ directly, and reconstructs $C$. The two triples $(n,a,C)$ are $(90,1,3)$ and $(146361946186458562560000,18,125)$. [Restriction on bases and completion search](odd_exponent_forest.md) [Factor archive and its verification](excess_product.py)

Run from the repository root with Python assertions enabled and GNU factor available.

~~~sh
python3 research/Erdos1052/external_supply.py
~~~

Claude Fable supplied the single-tree cancellation identity. Saevarl with Codex (gpt-6.2-astra) derived the cut bounds, the external-factor count and the finite classification. The forest and counting arguments are written proofs. The finite classification uses exact Python arithmetic. The unrestricted finiteness conjecture remains open.
