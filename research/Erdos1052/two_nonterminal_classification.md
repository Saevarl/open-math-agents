# Removing two nonterminal primes

Let $n=2^a m$ be unitary perfect with $m$ odd, $B=2^a+1$, $Q=m/B$. Let $R$ be the primes $r\mid Q$ whose successors $r^{v_r(n)}+1$ have an odd prime divisor.

**For every unitary perfect $n$ other than $6,60,90,87360$ and every set $U$ of at most two primes,**
$$
 \sum_{r\in R\setminus U}1/r>2^{-29}.
$$
**The complete list with $|R|\le2$ is $6,60,90,87360$.** There is no bound on the number of other primes dividing $Q$ in this classification. [Exact arithmetic certificate](two_nonterminal_classification.py) [Lean finite separation and reconstruction lemmas](two_nonterminal_classification.lean)

Write $T$ for the reciprocal sum after deletion and suppose $T\le2^{-29}$. The [one-deletion bound](two_nonterminal_primes.md) handles fewer than two deletions and implies that both deleted primes $p,q$ belong to $R$ outside the three previous exceptions. Applying it with $p$ and $q$ separately gives $1/p+T,1/q+T>1/16384$. As $1/16385+2^{-29}<1/16384$ and 16384 is composite, $p,q<16384$. Every prime in $R\setminus\{p,q\}$ is at least $2^{29}$.

Call the other residual primes terminal if their successors are powers of two. Each is a simple Mersenne prime outside $B$ with capacity one in the product of the odd successors. A seed is a prime dividing $B$; every seed successor has binary multiplier 2 or 4. The product of all odd inverse factors is $P=(1+2^{-a})/2$. These facts and the row valuation budgets are established in the [terminal case](mersenne_residual_gap.md).

## The two selected components

Take $K=2^{28}$ as a size cutoff on the components $p^e,q^f$. Call a component small when it is strictly below $K$. Its successor is smaller than the least possible prime in the outside set. Its odd prime factors must therefore be terminal primes, with at most the *other* selected base as an exception. The odd part must be nontrivial since the base is nonterminal. Sieve the 1,899 possible bases, enumerate their powers below $K$, and factor each odd part by trial division. An odd prime factor is exceptional if it is non-Mersenne or has multiplicity greater than one. More than one exceptional base is impossible. A single one has to be the other selected base and be below 16384. This leaves 953 patterns, 30 allowing a free partner and 923 forcing the partner. Partners can subsequently be excluded by the combined row budgets.

## Binary exponent at least 28

Initially select the actual terminals among $M=\{3,7,31,127,8191\}$ and set $Y=2^{22}$. Retain their components, the small selected components, and seed components other than $p^e,q^f$ with successor at most $Y$ supported on $\{2,p,q\}$ and the selected terminals. Let $V$ be this retained inverse product. Omitting a component $x$ has cost at most $1/(x+1)$ in the difference $V-P$. The retained product is strictly greater than $1/2$.

* The binary excess $P-1/2$ is at most $2^{-29}$. Each large selected component costs at most $1/K$.
* Outside nonseed nonterminal bases cost at most $T$. Seed rows containing an outside nonterminal and no large terminal cost at most $(9/4)T/(1-T)$. To sum their distinct successors, the binary factor contributes $3/4$, the squarefree terminal product contributes at most $8/5$, and the two selected bases at most $(3/2)(5/4)$. The Euler product over the outside primes, less one, is at most $T/(1-T)$. These losses together with the previous bullet are less than $2^{-25}$.
* If the first possible omitted Mersenne exponent is $j_0$, every omitted terminal costs $2^{-j}$, and the seed rows that use such terminals cost in total at most another $\sum_{j\ge j_0}2^{-j}$. Each terminal can be used only once. The combined bound is $4/2^{j_0}$, with $j_0=17$ initially.
* The remaining omitted seed rows have $y=b u p^i q^j>Y$, where $b=2$ or 4 and $u$ is squarefree on small terminals still available after paying the known rows. The certificate sums $1/y$ above the cutoff by geometric series. For each permitted $b,u,p^i$, the tail starting at $y>Y$ is at most $q/((q-1)y)$. Once $bup^i>Y$, the entire remaining double tail is at most $pq/((p-1)(q-1)bup^i)$. A finite exponent budget can stop either sum sooner.

For the retained rows, first account for every odd factor used by a small selected component. Discard a proposed pattern if a terminal is used twice or a known component exponent is exceeded. The unspent valuations at $p,q$ bound $i,j$ for seed options if their corresponding exponents are known. For each candidate successor $y\le Y$, verify by trial division that $y-1=r^u$ is a prime power at an available seed base. As $r\mid B$, $v_2(\operatorname{ord}_r2)=1+v_2(a)$; process each common positive order valuation separately. Include or skip the options, enforcing distinct seed bases, disjoint terminal occurrences and the two known valuation budgets. A subset with no seed option is also covered. At any node prune $V\le1/2$, or prune when $V$ exceeds $1/2$ plus all four loss bounds and all remaining candidate reciprocals. These exact comparisons enclose every possible completion.

To cover intervals of large partners when both selected components are large, one may omit one or both of their bases from the seed search. If $q\ge b$, omitting all eligible seed rows using $q$ costs at most $6p/(5(p-1)(b-1))$. This bounds distinct reciprocals over all squarefree small-terminal products, powers of $p$, and *positive* powers of $q$. If both bases are at least 1024, omitting them both costs at most $(6/5)((1024/1023)^2-1)$. These are additional losses on top of the four bounds. For each smaller $p$, a verified covering test at $b$ permits the search to skip every $q\ge b$; all smaller partners are tested individually. Every proposed interval has its own check. At $b=16384$ the interval can also be discarded directly by the base bound.

In addition to the interval tests, the executable checks 4,296 pairs with both components large, 57,863 with one small, and 620 matching patterns with both small (including immediate budget rejections). The three cases requiring refinement are the large pairs $(79,421),(79,439)$ and the mixed pair $151^1,19^f$. Add the Mersenne primes 131071 and 524287, raise $Y$ to $2^{28}$, and use $j_0=31$. Here $2^{23}-1$ is divisible by 47 and $2^{29}-1$ by 233. All three refined tests close. The verifier admits independently varying terminal sets and permits every exponent at a large selected prime.

## Binary exponents through 27

Now $B<2^{29}$. Outside nonterminal primes cannot be seeds. Each seed other than $p,q$ occurs in $n$ at its exact exponent in $B$ since a terminal cannot be a seed. All terminals have exponent index at most $a+1\le28$ and thus belong to the seven indicated Mersenne primes. For each $a$ factor $B$ exactly. Remove from its seed components up to two selected bases and adjoin every possible subset of terminals coprime to $B$.

If both selected components are large, the resulting $V$ satisfies $0<V-P\le2/K+T$. The least positive gap in this finite superset is $4958543904709239/1585267068834414592>2/K+2^{-29}$. Lean independently checks the sufficient lower bound $1/1024$ from the explicit seed table, whose factorization the Python search obtains directly.

If one selected component $p^e$ is small, insert it in this product, ensuring it exceeds the power at $p$ in $B$. Permit the second selected base to be absent from $B$ or to equal one of its other seed primes (using the forced partner if known). Exclude $p$ from the terminals. In this larger enumeration the least positive $V-P$ is $790680851725/21005070137032704$, above $1/K+2^{-29}$. Thus the second component cannot be large.

With both components small, no prime in the outside nonterminal set can receive a factor from $B$, either selected component's successor, a terminal row, or another seed row (the latter are at most $B+1<2^{29}$). If outside primes existed, their full prime powers would have to divide the product of the odd parts of their own successors, each smaller than the corresponding component. This contradicts the product inequality. Thus $T=0$ and the final component $z=q^f$ is determined by the exact balance.

Specifically, writing $V=D/H$ for the product after inserting the first small component and leaving out $z$, one has $V z/(z+1)=B/2^{a+1}$. Require the positive integral value
$$
 z=\frac{BH}{2^{a+1}D-BH}.
$$
Check that $z$ is a power of an allowed prime $q$, lies above the seed valuation there, has an odd successor factor and is consistent with all chosen bases. The only survivor is $90=2\cdot3^2\cdot5$, where $Q=15$ and the two nonterminal successors are 10 and 6. The three other listed solutions have no nonterminal. This proves the asserted deletion bound and classification. The unrestricted case can still have three or more nonterminal primes. The written coverage proof, Python certificate, and Lean checks have distinct roles. The Lean checks cover the indicated auxiliary results.
