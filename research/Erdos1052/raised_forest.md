# A uniform reciprocal bound for raised primes in unitary perfect numbers

Let $n=2^a BQ$ be unitary perfect, where $a=v_2(n)$ and $B=2^a+1$. The odd successor identity gives $B\mid n/2^a$ and
$$
  \prod_{p\mid BQ}(p^{e_p}+1)=2^{a+1}Q,\qquad e_p=v_p(n).
$$
All products indexed by $p$ below use odd primes. Write $b_p=v_p(B)$, $J=\{p:e_p>\max(1,b_p)\}$, $H=\sum_{p\in J}1/p$, and $C=\prod_{p\in J}p^{e_p-\max(1,b_p)}$.

**Every unitary perfect number other than $6,60,87360$ satisfies $H>2^{-39}$.** This holds for arbitrary $a$, arbitrary multiplicities in $C$, and arbitrarily many seed primes. In particular, if $J$ has $k>0$ elements, its smallest prime is less than $2^{39}k$.

**The complete list for $C\le7$ is $6,60,90,87360$.** Their excess products are $1,1,3,1$, respectively. The exclusions of 5 and 7 extend the previous classification for $C\le3$. [Earlier classifications and path estimates](squarefree_quotient.md)

Allowing prescribed raised factors in the path estimate extends the classification to $C\le125$. The only additional number in that range has $C=125$. [Classification through 125](exterior_gap.md)

The reciprocal bound and the classification have written proofs below. Lean verifies the finite large-exponent searches, the valuation at five for the original unitary-perfect predicate, and the exclusion of seven for that predicate. A separate Python search verifies the large-exponent exclusion of five even after omitting the restrictions on its seed status. [Lean finite searches](raised_gap.lean) [Lean valuation theorems](even_excess_five.lean) [Python search](raised_forest.py)

## Bounding the next component

Order the full odd prime powers $x=p^{e_p}$ by size. Their inverse abundancy product is $P=(1+2^{-a})/2$. After an initial segment write $V=N/D=\prod x/(x+1)$. Drop all successor factors in $J$ from the directed graph. Each remaining odd target $q\mid x+1$ divides $Q$, is a simple prime outside $B$, and occurs in just one successor. Thus $x\ge 2q-1$. Partition this forest into paths by continuing upwards from each leaf until reaching a previously assigned vertex. For a path starting at $s$, its inverse product is at least $1-2/(s+1)$, by the telescoping growth bound. The same estimate applies to a remaining segment of a path. [Path bound](divisor_paths.lean) [Forest construction and deleted edges](squarefree_quotient.md)

Keep a set $F$ of the simple primes in the initial segment still available as targets. A simple seed may be retained in $F$ even though it cannot be used. Suppose the next component is $x$. At most $|F|$ paths from the initial segment can continue, since each such path crosses the cut through a distinct available target. They lose at most $2|F|/x$ in inverse product. New paths starting at Mersenne leaves $2^i-1\ge x$ lose in total at most $\sum_{2^i\ge x+1}2/2^i\le4/x$. These inequalities follow by summing the path losses, since $\prod(1-h_i)\ge1-\sum h_i$ for $0\le h_i\le1$.

For a new leaf of the remaining kind, its successor has the form $2^i m$ with $i\ge1$, $m>1$, and all primes of $m$ in $J$. Each pair $(i,m)$ determines at most one leaf. Consequently these paths lose at most
$$
  2\left(\prod_{p\in J}(1-1/p)^{-1}-1\right)\le \frac{2H}{1-H}
$$
when $H<1$. Alternatively, if exactly one raised base has at most $f$ unspent occurrences in $Q$, at most $f$ new paths of this kind are possible, for loss at most $2f/x$.

## The uniform gap

Set $L=2^{39}$, $T=2^{38}$. Suppose $H\le1/L$ and $a\ge38$. At every visited state the checker establishes
$$
  A=2TN(L-3)>(T+1)D(L-1)=E.
$$
This rules out a completed solution at that state since $V>(1+1/T)/2\ge P$. For the next component the path estimates give
$$
 V\left(1-\frac{2}{L-1}-\frac{2|F|+4}{x}\right)\le P\le\frac{T+1}{2T},
 \qquad
 x\le\left\lfloor\frac{2TN(L-1)(2|F|+4)}{A-E}\right\rfloor .
$$
The checker also proves that this upper bound is strictly less than $2L-1$ at every state. Every raised prime is at least $L$. A raised component has size at least $L^2$, and a successor containing a raised prime has component size at least $2L-1$. Neither can occur at this step. Thus the next component is $x=2^i d-1$ with $i\ge1$, where $d$ is the product of a subset of $F$. The recursion visits every such candidate above the previous component and below or equal to the state bound. It rejects candidates with a common factor with $N$, those that reduce $V$ to at most $1/2$, and those certified to have two distinct prime factors. It removes the factors of $d$ from $F$ and allows a new simple component as an available target. Starting from $V=1$, $F=\varnothing$, the Python check visits 523 states to depth 24. Its largest next-component bound is 750,665,477,645, below $2L-1=1,099,511,627,775$.

Lean independently enumerates the subsets and exponents. Its compositeness filter requires two explicitly checked coprime factors greater than one to exclude a candidate. Any unclassified candidate remains available. The Boolean exhaustion theorem rechecks its depth limit, dyadic limit, positive denominator and strict invisibility bound on every visited branch. The axiom audit for this computation reports only propositional extensionality. [Kernel exhaustion](raised_gap.lean)

For $a\le37$, $B\le2^{37}+1<L$. Every seed base is below $L$, and the hypothesis on $H$ makes its full component exactly its power in $B$, also below $L$. Each subsequent odd successor factor remains below $L$. Away from the seed such a component is a simple prime, so its own odd successors also remain below $L$. The support reachable from 2 is the entire support by the outgoing-edge theorem. Hence $J$ is empty, giving precisely the three previously classified numbers. [Support theorem](support_cuts.lean) [Empty raised set](squarefree_quotient.md)

## A prime outside the binary exponent

For every positive even $a$, some $q\equiv2\pmod3$ has odd valuation in $B$ and satisfies $q\nmid a$. To prove this, first choose $p\equiv2\pmod3$ with odd $v_p(B)$, possible since $B\equiv2\pmod3$. If $p\mid a$, write $a=pd$ with $d<a$ even. By induction choose a witness $q$ for $d$. Lifting the exponent gives
$$
 v_q(2^a+1)=v_q(2^d+1)+v_q(p).
$$
If $q=p$, the right side is even, a contradiction. Otherwise $q\nmid a$ and retains its odd valuation. [Lean induction and valuation formula](coprime_seed.lean)

Suppose $a$ is even and $C=r^j$ with $r\equiv2\pmod3$ an odd prime and $j$ odd. If $r\mid B$, the product of the full seed components is $Br^j\equiv1\pmod3$. Also $v_3(n)\le1$. Two different seed components congruent to 2 modulo 3 would send two occurrences of 3 into the successor product. A single such component would make the product congruent to 2. Hence every seed component is 1 modulo 3. The induction witness $q$ must equal $r$, since its default component would be 2 modulo 3. In particular $r\nmid a$. The odd-prime lifting formula gives $v_r(2^a+1)=v_r(2^{r-1}-1)+v_r(a)$ at any odd seed. It follows that
$$
 e_r=j+\begin{cases}v_r(2^{r-1}-1)&r\mid B,\\1&r\nmid B.\end{cases}
$$
For $r=5$, this is always $j+1$. Lean checks this result for the original predicate. [Exact prime valuation](even_excess_five.lean)

## Excluding five and seven

If $C=5$, the component at 5 is 25. The even case follows from the preceding theorem. At odd $a$, five never divides $B$, so its default exponent is one. The successor 26 forces 13 into $Q$. Since 13 is unraised, its component is the simple nonseed 13, and its successor 14 likewise forces the simple component 7. All odd targets outside five are simple and used at most once. There are at most two occurrences of five in $Q$.

For $a\ge196$, set $T=2^{196}$. With $f$ occurrences of five remaining, the second path estimate gives the upper bound
$$
 x\le\left\lfloor\frac{2TN(2|F|+2f+4)}{2TN-(T+1)D}\right\rfloor
$$
whenever the denominator is positive. The search checks positivity at every state, includes $7,13,25$ in order, and enumerates $x+1=2^i 5^h d$ for $0\le h\le f$ and $d$ a subset product from $F$. Every full component is coprime to the prefix product and the only one divisible by five is 25. The independent Python search allows two occurrences of five and all other prime powers throughout, with no seed-order conditions. Its 51,927 states have depth at most 34 and give no solution. The largest bound is 25,886,780,023,259,010.

For the independent Lean replay at even $a$, if five divides $B$ it takes precisely one occurrence in $Q$. Otherwise $4\mid a$, the seed components multiply to $B\equiv2\pmod3$, and $v_3(n)\le1$. Thus the unique component supplying three is a seed. Its base is 1 modulo 8, since its binary order has 2-adic valuation $1+v_2(a)\ge3$. Such a component cannot be an available target itself. Imposing these two cases reduces the calculation to two kernel evaluations. The odd case also has a separate kernel-checked finite exclusion. For $a\le195$, the exact excess-product search with $C\le7$ visits 1,183 states and gives $6,60,90,87360$. [Kernel searches](raised_gap.lean) [Odd-exponent proof](odd_excess_five.md) [Bounded-exponent search](excess_product.py)

Finally $C=7$ is impossible. The powers of two modulo seven are 1, 2, and 4, so seven never divides $B$. Its component would be 49, forcing $25\mid Q$ through the successor 50. An unraised five has at most one occurrence in $Q$. Lean proves this contradiction directly for the original predicate. [Exclusion of seven](even_excess_five.lean)
