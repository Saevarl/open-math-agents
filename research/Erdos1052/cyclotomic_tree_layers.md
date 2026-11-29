# Cyclotomic layers in the seed trees of a unitary perfect number

Let $a=v_2(n)>0$ for a unitary perfect number $n$. Write $a=hu$ with $h$ a power of two and $u$ odd. Put $B=2^a+1$, $k=\omega(u)$, and $D$ equal to the external supply to all raised trees. Take $D=1$ for empty raised support. Write $f=\Omega(D)$, counting prime factors with multiplicity, and put $c=1$ when $a$ is even and $c=2$ when $a$ is odd. [External supply and the forest](external_supply.md)

For all $a$ one has
$$
 P(u):=\#\{d\mid u:\omega(d)\text{ even}\}
 =\frac{\tau(u)+\prod_{p^e\parallel u}(1-e)}2
 \ \le\ f+c+\sum_{p\mid\gcd(u,B)}v_p(u).
$$
Restricting to squarefree divisors gives $2^{k-1}\le f+c+\omega(\gcd(u,B))$ for $k\ge1$. In particular **for bounded $f$, unbounded $\Omega(u)$ requires $u=p^j$ or $u=p^j q$ with $p,q$ distinct primes**, apart from bounded $\Omega(u)$. In the second family a sufficiently large $j$ forces $q$ to be half the multiplicative order of $2^h$ modulo $p$, and hence $2hq\mid p-1$. These results allow arbitrary binary exponents, raised bases and raised multiplicities. They extend the odd-exponent counting result to every even exponent. [Modular bound at odd exponents](squarefree_exponent_layers.md)

## Counting disjoint groups of seed trees

Call $V>1$ a unitary seed divisor when $V\mid B$ and $\gcd(V,B/V)=1$. It selects whole seed powers. Call such a group clean if every selected seed is unraised and none of its successor trees supplies any raised prime. If a group fails either condition, it uses at least one occurrence of a prime in $D$. This occurrence comes either from the seed itself or from its tree. Disjoint unitary seed divisors use disjoint occurrences.

For a clean group let $z$ be the product of all its components and $w=v_2(\sigma^*(z))$. Each odd edge to a simple target cancels that target's denominator. Thus $V\sigma^*(z)=2^w z$. Since $1<\sigma^*(z)/z<2$, $2^w$ is uniquely the power of two strictly between $V$ and $2V$. Every tree here has a leaf without odd successor factors. Its component is a Mersenne prime. Indeed $p^e+1$ cannot be a power of two for even $e>0$, by reduction modulo eight. For odd $e>1$, division by $p+1$ leaves an odd factor greater than one.

For $d\mid u$ put $L_d=\Phi_{2d}(2^h)$. These integers multiply to $B$. Let $s=\operatorname{rad}(d)$, $y=2^{hd/s}$, and $P=2^{h\varphi(d)}$. Möbius inversion gives
$$
 L_d/P=\prod_{j\mid s}(1+y^{-j})^{\mu(s/j)}.
$$
When $\omega(d)$ is even, $1<L_d/P\le1+1/y$. When it is odd, $(1+1/y)^{-1}<L_d/P<1$. To see this, first give the term at $j=1$ a positive sign, replacing the product by its inverse if necessary. The absolute sum of all later logarithms is at most $\sum_{j\ge3,\ j\ \mathrm{odd}}y^{-j}=y^{-1}/(y^2-1)<\log(1+y^{-1})$. For $s>1$, the smallest index $j>1$ is prime and has negative sign. The remaining absolute sum is at most $y^{-j}/(y^2-1)<\log(1+y^{-j})$. This also proves the upper bound by the first term alone. At $s=1$ the product is exactly $1+1/y$.

Suppose $L_d$ is unitary and clean. When $\omega(d)$ is even its trees have abundancy $2P/L_d\ge 2/(1+1/y)$. At even $a$ this is at least $8/5$, so there can be at most one such disjoint group. At odd $a$ it is at least $4/3$, so there can be at most two. In either case more groups would have product exceeding the total abundancy two. When $\omega(d)$ is odd the abundancy is $P/L_d<1+1/y$. Then every component in the group exceeds $y$. In particular the group contains a Mersenne prime $2^\ell-1$ with $\ell>hd/\operatorname{rad}(d)$. Disjoint groups yield distinct primes.

It remains to count failures of unitarity. For $p\mid B$ put $m_p=\operatorname{ord}_p(2^h)/2$. Then $m_p\mid u$ and $p\nmid m_p$. For $j\mid u$ the valuation of $(2^h)^j+1$ vanishes unless $m_p\mid j$, when it is $v_p((2^h)^{m_p}+1)+v_p(j/m_p)$ by lifting. In the factorization indexed by divisors this means that $p$ occurs at $d=m_p$ and, with valuation one each, at $d=m_p p^i$ for $1\le i\le v_p(u)$. One can verify the assertion by summing the proposed valuations over divisors of each $j$. A shared prime therefore divides $\gcd(u,B)$. Among these indices at most $v_p(u)$ have even $\omega(d)$, since the first has opposite parity to all the others. Among squarefree indices at most one has even $\omega(d)$. Removing the spoiled indices proves both estimates. The displayed formula for $P(u)$ follows by expanding $\prod(1-v_p(u))$ over the prime divisors of $u$.

Consequently for every fixed $\epsilon>0$, outside $o(X)$ integers $a\le X$, any solution has $\log D\ge(\log X)^{\log2-\epsilon}$ for large $X$. This follows from the squarefree bound and the usual second-moment lower estimate for the number of odd prime divisors. The exceptional set is measured among all binary exponents, including those which support no solution. [Second-moment argument](odd_exponent_forest.md)

## The remaining exponent shapes

Write $u=\prod_{i=1}^{k}p_i^{e_i}$. Positive layers include 1 and all divisors supported on a pair of bases. Therefore
$$
 1+\sum_{i<j}e_i e_j\le f+c+\sum_i e_i.
$$
Using $e_i e_j\ge e_i+e_j-1$ shows that $(k-2)\Omega(u)\le f+c-1+\binom{k}{2}$. The squarefree bound already bounds $k$ in terms of $f$. For $k=2$ the product $(e_1-1)(e_2-1)$ is at most $f+c$. Hence if $\Omega(u)$ exceeds a constant depending only on $f$, $u=p^j$ or $p^j q$.

In the mixed case the positive indices are $1,pq,p^2q,\ldots,p^jq$. The prime $q$ in $\gcd(u,B)$ can spoil at most one positive index. The shared prime $p$ can spoil at most one more unless $m_p=q$. Indeed all its indices after the first are $m_p p^i$, with $m_p\mid q$. Thus $j>f+c+1$ forces $m_p=q$. Since $h$ is a power of two, $\operatorname{ord}_p(2)=2hq$, giving $p>q$. All the negative indices $p^i$ for $1\le i\le j$ are now unitary. The prime $p$ occurs only at indices divisible by $q$, and $q<p$ cannot have half-order $p^i$. Consequently all but at most $f$ of those $j$ layers contain distinct Mersenne primes whose exponents exceed $hp^{i-1}$. In particular if $j>f+c+1$, some Mersenne prime divisor of $n$ has exponent greater than $hp^{j-f-1}$. The same negative-layer conclusion holds for $u=p^j$ when $p\nmid2^h+1$ and $j>f$.

For $u=p^j$ and $p\mid2^h+1$, the repeated shared prime is the only obstruction to unitarity. For $i\ge2$, divide $L_{p^i}$ by $p$ and take the resulting unitary block $V$. With $m=\lfloor\log_2 p\rfloor$, $y=2^{hp^{i-1}}>2p$ and $P=2^{h\varphi(p^i)}$, one has
$$
       2^{-m-1}<V/P<2^{-m}.
$$
The lower bound follows from $L_{p^i}/P>y/(y+1)$ and $p\le2^{m+1}-1$. These blocks exceed one since $P\ge 2^{p(p-1)}$. When clean each has abundancy $(p/2^m)(P/L_{p^i})>p/2^m$. At most $f$ of the $j-1$ blocks are charged. This gives
$$
              j<1+f+\frac{\log 2}{\log(p/2^{\lfloor\log_2 p\rfloor})}.
$$
In particular a fixed odd prime cannot have unbounded multiplicity here at bounded $f$. The bound can grow when $p$ itself varies.

## Lowering the binary exponent

Let $b<a$ with $a/b$ an odd integer. Suppose $Q=(2^a+1)/(2^b+1)$ is a unitary seed divisor and its group is clean. Write $n=2^a z v$, where $z$ is the group product. Then **$2^b v$ is unitary perfect with exactly the same raised support, excess product and external supply**.

Indeed $2^{a-b-1}<Q<2^{a-b}$, so the group weight is $w=a-b$. Consequently
$$
 \frac{\sigma^*(z)}z\,(1+2^{-a})
                   =\frac{2^{a-b}}Q(1+2^{-a})=1+2^{-b}.
$$
Multiplicativity proves the assertion of perfection. The factors removed were all unraised and supplied no raised prime. The surviving seed powers have the same valuations in $2^a+1$ and $2^b+1$ by unitarity. All other surviving components and their successors are unchanged, which proves the remaining assertions. Every component removed strictly exceeds $2^b$, since $\sigma^*(z)/z=(1+2^{-b})/(1+2^{-a})<1+2^{-b}$. The coprimality condition on $Q$ is equivalent to $\gcd(2^b+1,a/b)=1$ by reducing the alternating geometric quotient modulo $2^b+1$.

Lean verifies the uniqueness of the dyadic weight and the contraction for the original unitary-perfect predicate from the disconnected block's balance and coprimality hypotheses. The kernel also checks that a closed seed block with supply $2^b+1$ and weight $b+1$ gives an actual unitary perfect number. The forest applications and the cyclotomic counting theorem above are written proofs. Exact arithmetic checked 600 layers across $1\le a\le195$. Of the 291 positive layers, 48 fail unitarity. In the five known examples the only clean contraction is $87360\to60$, changing $a=6$ to $b=2$ and removing the components 7 and 13. [Lean theorem](replace_unitary_factor.lean) [Arithmetic replay](cyclotomic_tree_layers.py)

## A bounded external prime on each fixed binary progression

**Fix a positive integer $b_0\notin\{1,2,6\}$ and an upper bound $F$ on $\Omega(D)$. If $a/b_0$ is an odd integer, then some prime of $D$ is bounded by an effectively computable constant depending only on $b_0,F$.** The number and multiplicities of the raised primes inside the cut are unrestricted.

First suppose $b\mid a$, $a/b$ is odd and $\gcd(2^b+1,a/b)=1$. Then $2^b+1$ itself is a unitary divisor of $B$. If this seed group is clean, its component product $z$ has abundancy $2^{b+1}/(2^b+1)$, by the unique dyadic weight. Hence $2^b z$ is unitary perfect. Its seeds have exactly their valuations in $2^b+1$, and its other odd components are simple nonseeds. The empty-excess classification therefore gives $b=1,2$ or $6$. For any other $b$ at least one seed in this group is raised, or some first raised prime is reached from an unraised tree in it. That prime contributes to $D$ and is at most the largest prime-power component in $2^b+1$, since the retained odd successors decrease after the seed root. [Empty-excess classification](squarefree_quotient.md)

To produce a bounded $b$ satisfying this coprimality condition we need a multiplicity bound. For **every** odd $p\mid\gcd(u,B)$ one has
$$
                  v_p(u)\le f+k+2p-1 .
$$
Consider the indices $d=m_p p^i$ for $2\le i\le v_p(u)$. Here $L_d$ has valuation exactly one at $p$. An imprimitive prime at any such index must be the largest prime factor of $d$, since the half-order of $2^h$ at a prime $t$ is less than $t$. Thus only $p$ can be imprimitive. Unless some other prime $t\mid u$ has $m_t=d$, the quotient $V=L_d/p$ is a unitary seed divisor. There are at most $k-1$ such exceptional indices. The remaining $V$ are pairwise coprime and all exceed one, since $P=2^{h\varphi(d)}\ge2^{p(p-1)}$.

Put $A=2^{\lfloor\log_2 p\rfloor}$ and $R=L_d/P$. Here $y\ge2^p>2p$. Our cyclotomic bounds imply $(1+1/(2p))^{-1}<R<1+1/(2p)$. Since $A+1\le p\le2A-1$, this places $V/P$ strictly between $1/(2A)$ and $1/A$. A clean block therefore has abundancy $p/(AR)>1+1/(2p)$. For the last comparison use $(p-1)(2p+1)^2<4p^3$. At most $2p-1$ blocks can be clean, because $(1+1/(2p))^{2p}\ge2$. At most $f$ further blocks are charged. This proves the multiplicity bound, with room to replace $2p-1$ by the corresponding logarithmic bound when $R<1$.

Let $K$ be the largest $k\ge1$ with $2^{k-1}\le F+2+k$. The squarefree estimate ensures $\omega(u)\le K$. Start at $b=b_0$. While an odd prime $p$ divides both $2^b+1$ and $a/b$, multiply $b$ by the full power of $p$ remaining in $a/b$. Each such $p$ divides $B$ and is at most $2^b+1$. Its exponent is bounded by $F+K+2p$. Each step exhausts a new prime of $u$, so after at most $K$ steps the process stops. For an explicit bound set $G_0=b_0$ and
$$
 G_{i+1}=G_i(2^{G_i}+1)^{F+K+2(2^{G_i}+1)}.
$$
The final $b$ is at most $G_K$ and is an odd multiple of $b_0$, so $b\notin\{1,2,6\}$. The preceding graft now gives a prime of $D$ at most $2^{G_K}+1$.

Two progressions admit much smaller constants. If $a\equiv4\pmod8$ and every prime of $D$ exceeds 41,761, then $f\ge236$. If $a\equiv8\pmod{16}$ and every prime of $D$ exceeds 65,537, then $f\ge836$. In the first case 17 is a seed and cannot be raised. A collision in its successor tree would hit a first raised prime in the verified path and supply that prime externally. Therefore $256\mid e_{17}$. By lifting $e_{17}=1+v_{17}(a)$, so $v_{17}(u)\ge255$. Similarly $1024\mid e_{257}$ and $v_{257}(u)\ge1023$ in the second case. For these seed primes $p$, $m_p=1$ and $L_{p^i}/P<1$ for $i\ge2$. A clean stripped block has abundancy exceeding $17/16$ or $257/256$. Hence at most 11 or 177 can be clean, and $v_p(u)\le f+k+11$ or $f+k+177$ respectively. The squarefree bound $2^{k-1}\le f+1+k$ implies $k\le8$ if $f\le235$, and $k\le10$ if $f\le835$. Substitution contradicts the respective lower bounds. [Checked collision paths](fermats_raised_collision.md)

## Excluded progressions for prime external supply

Suppose $D$ itself is prime, with no restriction on the number or multiplicities of the raised bases. Then

* An odd $a$ is coprime to three.
* If $a$ is twice an odd number, $5\nmid a$ and $9\nmid a$.
* The values $2,3,5$ are impossible for $v_2(a)$.

Here $k\le3$ by the squarefree bound. For any two different prime divisors of $u$ with exponents $i,j$, $(i-1)(j-1)\le f+c$. Indeed terms involving any further prime in the pair-count estimate absorb its exponent. In each case below the first raised prime reached down an unraised seed tree divides $D$; if the seed itself is raised it already divides $D$. Outside the explicitly tested primes every displayed edge therefore lands on a simple nonseed. A demand for an unraised seed or two demands for the same simple prime give a contradiction.

For odd $a$ divisible by three, assume first the candidate external prime avoids the displayed paths. The seed at three is unraised with $e_3=1+v_3(a)$. In the stripped-block bound for $p=3,m_3=1$, a clean block at $i\ge2$ costs more than $3/2$ in abundancy. Hence there is at most one such clean block, giving $v_3(a)\le f+k+1\le5$. If $e_3=2,6$, the successor forces $5\to3$, returning to the unraised seed; if $e_3=4$, it forces $41\to3$. The remaining possibilities $e_3=3,5$ imply $9\mid a$, so 19 is a seed. If $19\mid a$, the pair estimate and $v_3(a)\ge2$ give $v_{19}(a)\le4$. Thus $e_{19}=1+v_{19}(a)\le5$. For odd $e_{19}$ the successor forces $5\to3$. For binary exponent of $e_{19}$ equal to one or two, the checked paths give respectively a repeated 7 below 181 or a repeated 3 below 17. This leaves only $3,5,7,13,17,19,41,181$ as possible values of $D$.

For $a$ twice an odd multiple of five, the seeds 5 and 41 are both present. Their full unraised exponents equal $1+v_5(a)$ and $1+v_{41}(a)$ by lifting at $2^2+1$ and $2^{10}+1$. The multiplicity proof for $p=5$ has $m_p=1$ and at most three clean stripped blocks since $(5/4)^4>2$. For $p=41$, $m_p=5$ and $R<1+2^{-10}$ at $i\ge2$, so each clean block has abundancy greater than $5/4$ here too. This gives $2\le e_5\le8$ and $1\le e_{41}\le8$. If $e_5=4$, the forced chain $313\to157\to79\to5$ returns to the seed. If $e_5=8$, the successor contains 17, whose successor contains $3^2$. For the remaining $e_5$, an odd exponent supplies 3, and an exponent two modulo four supplies $13\to7$. An odd $e_{41}$ supplies both 3 and 7 through $41+1$. Thus one of these demands repeats. For $e_{41}$ of binary valuation one, two or three, the checked paths instead repeat respectively 29, 3 or 3.

If $a$ is twice an odd multiple of nine, we can now assume $5\nmid a$. Outside the small candidate supplies, 5 is then a simple seed. The primes 37 and 109 are seeds because $2^{18}+1=5\cdot13\cdot37\cdot109$. An odd $e_{109}$ supplies the seed 5 and an odd $e_{37}$ forces $19\to5$. Thus both full exponents would have to be even, implying $37\cdot109\mid a$ by lifting (both initial valuations are one). Since $3^2\mid u$ and $k\le3$, the prime divisors of $u$ would be exactly $3,37,109$. The prime 3 does not divide $B$. With $i=v_{37}(u)$ and $j=v_{109}(u)$, the positive-layer bound would imply $1+2i+2j+ij\le 2+i+j$, impossible for $i,j\ge1$.

For $v_2(a)=2,3$, use the preceding multiplicity thresholds with $f=1$. If the external prime avoided the union of the explicit witness paths and their seed, the exact same divisibility and multiplicity argument would apply. This leaves only the primes in those finite lists. For $v_2(a)=5$, both $641$ and $6700417$ are seeds to valuation $1+v_p(a)$ since $2^{32}+1=641\cdot6700417$. At either seed the checker gives a repeated target for an odd exponent and for an exponent two modulo four. Unless some path prime or the seed itself supplies $D$, both full exponents must be multiples of four. Then both valuations in $u$ are at least three, violating $(i-1)(j-1)\le2$.

The $D\le125$ classification already covers all smaller candidate primes. Its sole solution with prime $D$ is $90$ with $a=1$. For each candidate above 125 the checker exhausts the binary complement from $a=1$ upwards, allowing every prime of the odd complement other than $D$. Across all cases, 6,193 states yield only $(D,a)=(257,8),(65537,16)$. The first exponent is ruled out by the known lower bound $a>10$ for any new solution. The known numbers have no exponent eight. The second candidate comes only from the $v_2(a)=3$ witness list, whereas $v_2(16)=4$. This proves all the exclusions. [Complete paths and arithmetic search](cyclotomic_tree_layers.py) [Complement estimates](small_external_supply.md) [Wall, introduction, citing Subbarao–Cook–Newberry–Weber](https://www.fq.math.ca/Scanned/26-4/wall.pdf)

## A uniform bound on the multiplicity of a shared prime

For a clean group write its inverse abundancy as $1-g$. Every leaf $2^\ell-1$ in the group satisfies $2^{-\ell}\le g$. Partition the group into paths from its leaves by extending each toward its seed until reaching an already assigned component. A path from $q$ loses at most $2/(q+1)$ in inverse abundancy. Summing over paths bounds $g$, and summing over disjoint groups counts each Mersenne exponent at most once. In particular, for groups with $g\le U<1/4$ only odd leaf exponents can occur. If $L$ is the first odd integer with $2^{-L}\le U$, the sum of all their losses is at most $2\sum_{j\ge0}2^{-L-2j}\le 8U/3$. It is also at most $1/3$ since $L\ge3$. [Graham's path estimate and its Lean proof](divisor_paths.md)

For the stripped blocks $V_i=L_{m_pp^i}/p$ above, put $A=2^{\lfloor\log_2p\rfloor}$, $R=L_{m_pp^i}/P$, and $\delta=1-A/p$. A clean block has $g=1-AR/p$. The cyclotomic bounds give $|g-\delta|\le\eta\delta$ with $\eta=A/((p-A)y)\le(p-1)/2^p$, since $i\ge2$. At most two of these blocks are clean, uniformly in $p$.

* For $p=3$, $g\ge1/4$. Three disjoint clean blocks would have inverse product at most $(3/4)^3<1/2$, impossible even before including the other components.
* For $p=5$, $7/40\le g\le9/40$. Their sum is at most $1/3<2(7/40)$.
* For $p\ge7$, $\eta\le3/64$. Set $l=(1-\eta)\delta$ and $U=(1+\eta)\delta$, so $U/l\le67/61$. When $U<1/4$, three blocks would require $3l\le 8U/3$, contradicted by $8\cdot67<9\cdot61$. Otherwise $l\ge61/268$ and three blocks would have inverse product at most $(207/268)^3<1/2$.

The first index, the at most $k-1$ indices affected by another prime, and the at most $f$ charged blocks consequently give
$$
  v_p(u)\le f+k+2\quad(p\mid\gcd(u,B)),\qquad
  P(u)\le f+c+k(f+k+2).
$$
For bounded $f$, $k$ is bounded by the squarefree estimate. If $k\ge2$, every exponent $e_i$ is bounded by $P(u)-1$ because all pair divisors contribute. Thus unbounded $\Omega(u)$ at bounded $f$ is possible only in the remaining shape $u=p^j$ with $p\nmid 2^h+1$. This removes the mixed $p^j q$ exception in the initial estimate.

## The precise Mersenne prime required in a clean layer

**If $a'/b\ge3$ is odd, $b\ge2$, and $V=(2^{a'}+1)/(2^b+1)$ is a clean unitary divisor of the full seed $B$, then $2^{b+1}-1$ is a prime divisor of the solution.** This includes interior layers $a'\mid a$, whenever the stated unitarity holds. Set $Y=2^b$ and $Z=2^{a'-b}$. The weight is $a'-b$, since $Z/2<V<Z$. The inverse loss of the group is exactly
$$
      g=1-V/Z=(1-1/Z)/(Y+1),\qquad 2/(3Y)<g<1/Y .
$$
Here $Y\ge4, Z\ge16$. Every leaf exponent is therefore at least $b+1$. If $b+1$ is absent, every exponent is an odd integer at least $b+2$. Even allowing every such odd integer, the path budget is at most $2\cdot2^{-(b+2)}/(1-1/4)=2/(3Y)$, a contradiction. Lean checks the finite geometric bound, the rational inequalities and the implication from the forest tail estimate. The construction of the paths and its applications below are written proofs. [Lean verification](mersenne_leaf_cutoff.lean)

It follows that **for fixed $h=2^{v_2(a)}$ and bounded $f=\Omega(D)$, the number of odd prime factors of $a$, counted with multiplicity, is effectively bounded.** Only $u=p^j$ with $p\nmid 2^h+1$ remains to consider. Its $j$ layers $a'=hp^{s+1}, b=hp^s$, $0\le s<j$, are unitary, and at most $f$ can be charged. When $h=1$, every $s\ge1$ gives odd $b\ge3$, so the required exponent $b+1$ is even and composite. Hence $j\le f+1$.

For $h\ge2$, choose a prime $t\mid h+1$. If $p\ne t$, all indices $s=(t-1)i$, $i\ge1$, have $t\mid hp^s+1$ and $hp^s+1>t$. Each uses a charge by the leaf theorem, giving $j\le(t-1)(f+1)$. If $p=t$, choose a prime $t'\mid ht+1$, distinct from $p$. All $s=1+(t'-1)i$, $i\ge1$, likewise use a charge and $j\le1+(t'-1)(f+1)$. These bounds depend only on $h,f$. In particular fixing $v_2(a)$, bounding the primes dividing $a$, and bounding $\Omega(D)$ gives finitely many unitary perfect numbers by the known finiteness at each fixed binary exponent. [Fixed-exponent finiteness, Subbarao and Warren](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf)

**For a clean layer with $a'=3b$ and $b\ge2$, $b$ itself must be a power of two.** The binary weight of all the trees is $2b$. The required leaf has weight $b+1$, and another leaf would have weight at least $b+2$. Hence there is just one tree and it is a path. Its seed component is exactly $V=2^{2b}-2^b+1$. Following the path up from $q=2^{b+1}-1$, every step satisfies $x+1=2^i x_{\rm old}$. Thus $x-1=2^i(x_{\rm old}-1)+(2^i-2)$. The remaining exponents $i$ sum to $b-1$, and $V-1=2^{b-1}(q-1)$, forcing every $i=1$. The successive full components are exactly $1+2^j(2^b-1)$, $1\le j\le b$.

Write $b=h'v$ with $v\ge3$ odd and $h'$ a power of two. Choose a prime $t\mid2^{h'}+1$; its order $d=\operatorname{ord}_t(2)$ satisfies $2\le d\le2h'\le b-1$. Since $2^b\equiv-1\pmod t$, the path component at $j=d-1$ is divisible by $t$. But $t$ belongs to the complementary seed $2^b+1$, and cannot occur in the disjoint clean layer. This is impossible. For $u=3^j$ with $3\nmid 2^h+1$, all $s\ge1$ therefore use a charge even when $h$ varies, giving $j\le f+1$. The known clean lift $b=2\to6$ has the path $7,13$.

As a further finite case, if $D$ is prime and $v_2(a)=4$, then $a=16$ and $D=65537$. The unraised seed at 65537 would have exponent $1+v_{65537}(u)\le7$ since $k\le3$; if 65537 is raised it itself supplies $D$. For the unraised case the successor paths checked below cover the three possible binary valuations of that exponent and force $D\in\{3,5,17,8681,65537\}$. The small-supply classification excludes the first three here. The exhaustive complementary searches take 27 states for 8681 and 12 for 65537, yielding only the empty odd complement at $a=16,D=65537$. The existence of a unitary perfect number in that remaining case is undecided by this calculation.


Saevarl with Codex (gpt-6.2-astra). This argument uses the cancellation in seed trees from the work with Claude Fable. An absolute bound on the binary exponent and the finiteness of the original set remain open.
