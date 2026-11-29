# What the factor 3 forces in a unitary perfect number

Write $a=v_2(n)$ and let $R$ consist of the odd primes $q$ for which $q^2\mid n$. Put $H=\sum_{q\in R}1/q$. The unitary perfect balance is $(1+2^{-a})\prod_{p^e\parallel n,\ p\text{ odd}}(1+p^{-e})=2$.

* For odd $a\ge7$, $H>1/16$. For odd $a\ge9$, $H>1/15$, and for odd $a\ge11$, $H>2/29$. If there is just one repeated odd prime and $a$ is odd, that prime is 3 or 5.
* For odd $a\ge7$, deleting any repeated prime at least 7 leaves reciprocal mass greater than $1/64$. Deleting any two such primes leaves mass greater than $1/256$. After any three such deletions it exceeds $1/4096$. In particular, if neither 3 nor 5 is repeated, the three least repeated primes satisfy $p<16k$, $q<64(k-1)$ and $r<256(k-2)$, where $k=|R|$.
* If $3\nmid n$, then $H>5/27$ and at least twelve distinct odd primes are repeated. Even after deleting any eleven repeated odd primes, the sum of the reciprocals of the remaining repeated bases exceeds $1/1024$.
* If 5 is the only repeated odd prime and $a$ is odd, its exponent is divisible by four and exceeds 283. More generally, for any number of repeated bases and odd $a$, if $e=v_5(n)$ is twice an odd integer, the repeated bases other than 5 have reciprocal sum greater than $2^{-38}$ for $e=2$ and greater than $1/512$ for $e\ge6$. [Proof and certificate](five_residual.md)

For arbitrary parity and arbitrary 3-adic valuation, the repeated odd primes together with the prime divisors congruent to 2 modulo 3, excluding 2 and 3, obey a separate uniform reciprocal-sum bound. [Proof and checks](exceptional_mass.md)

These conditions leave the finiteness of the full set open.

## The paths when 3 is unavailable as a parent

If $a$ is odd, then $3\mid2^a+1$. When 3 is repeated, $H\ge1/3$ already. Otherwise 3 is simple and the seed uses its only occurrence on the divisor-sum side. Consequently $3\nmid p^e+1$ for every odd component $p^e$. In particular every simple odd prime other than 3 is $1\bmod3$. If $3\nmid n$, the same restriction holds and there is no component at 3. All known solutions with $a<8$ contain 3, and the only one with an odd repeated base and odd $a$ among them is 90. [Subbarao, Cook, Newberry and Weber, Theorem 1](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf)

Use the simple-prime graph with an edge from $t$ to $p$ when $t\mid p+1$. Each simple prime has at most one successor by its exact valuation. At each $p$ with one or more simple parents choose one of them. This gives disjoint increasing paths covering the simple primes. Every source $r$ has $r+1=2^k u$, where $k\ge1$ and $u$ is supported on $R$. The simple prime 3, when present, lies on a singleton. On all other paths a successor $s$ of $r$ satisfies $s=2mr-1$ with $m\equiv1\pmod3$. A path beginning at $r$ contributes at most $(r+1)/(r-1)$, by the telescoping bound from $s\ge2r-1$. This uses Graham's increasing-prime argument and the parent selection used in the upstream weight bounds. [Graham](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf), [path bound](divisor_paths.md)

At $r=7,31$ the immediate candidate $s=2r-1$ is prime but $2s-1$ equals 25 or 121. If the path skips $s$, its next prime is at least $8r-1$. If it includes $s$, the next prime is at least $8s-1$. The larger bound is $(1+1/r)(1+1/s)8s/(8s-2)$, giving $B_7=64/51$ and $B_{31}=256/243$. All Mersenne sources together, including a possible 3, therefore contribute at most

$$
U=\frac43 B_7 B_{31}
\prod_{r\in\{127,8191,131071,524287,2147483647\}}\frac{r+1}{r-1}\cdot(1-2^{-59})^{-1}<\frac{224}{125}.
$$

The eight possible small roots are obtained by checking primes $k<61$ for $2^k-1$. The larger roots cost at most the inverse of $1-\sum_{k\ge61}2^{1-k}$. When 3 is absent the bound is $3U/4$. [Mersenne root calculation](mersenne_chains.md), [Lean proofs of the path caps and rational bounds](odd_binary_sources.lean)

## A lower bound on the reciprocal sum

For a source with $u>1$, the condition $2^ku\equiv2\pmod3$ fixes the parity of $k$. Either parity contributes at most $2/3$ to $\sum 2^{-k}$. Put $Z=\prod_{q\in R}(1-1/q)^{-1}$. Summing over the possible source labels gives $\sum 2/(r+1)\le(4/3)(Z-1)$. The product of their path caps is at most the inverse of one minus this sum whenever the sum is less than one. Also $Z\le1/(1-H)$ for $H<1$. The repeated components contribute at most $1/(1-H^2)$ because $\sum q^{-e_q}\le\sum q^{-2}\le H^2$ and $1+x\le1/(1-x)$. Consequently the entire odd product is at most

$$
\frac{U}{(1+H)(1-7H/3)}\qquad(0\le H<3/7).
$$

The denominator decreases. At $H=1/16$ this is below $256/129$, the required odd product for $a=7$. At $H=1/15$ it is below $1024/513$, required for $a=9$. At $H=2/29$ the bound is below $4096/2049$, required for $a\ge11$. For $3\nmid n$, replace $U$ by $3U/4$. At $H=5/27$ the bound is below $2048/1025$, required for $a\ge10$. The existing formal bound of @adammcarter gives $a\ge125$ in this case.

If $R=\{q\}$ and $q\ne3$, the bound on the sum $\sum_{u>1}2/(r+1)$ is $W=4/[3(q-1)]$ for $q\equiv1\pmod3$. For $q\equiv2\pmod3$, summing odd and even exponents of $q$ separately gives $W=(2q+4)/[3(q^2-1)]$. Thus the odd product is at most $U(1+1/q^2)/(1-W)$. For $q\ge17$, already the first, larger expression for $W$ excludes every $q$ by monotonicity. For $q=11$ use the second expression. For $q=7$ omit $B_7$ since 7 is repeated. For $q=13$ its absence as a simple prime changes the cap at 7 to $(8/7)(56/54)$. Each result is below $256/129$. The restriction to bases 3 and 5 also follows from @Rexarrior’s earlier theorem for a single repeated base at least 7 and odd $a$. [Exact comparisons](odd_binary_sources.py), [prior single-base proof](https://github.com/lefttosolve2/open-math-agents/pull/43426)

## Several repeated bases

For a fixed set $B$ of possible repeated primes, enumerate $y=2^k\prod_{q\in B}q^{j_q}$ up to a cutoff $M$, with $k\ge1$. A source is possible only when $y\equiv2\pmod3$ and $r=y-1$ is prime, $r>3$, $r\notin B$. For each such label use the general path cap above. On small sources improve it by bounding three successive steps. At each step explicitly try the multipliers $m=1,4,\ldots,64$ and give all $m\ge67$ the cap $134r/(134r-2)$ for the successor path. A failed Fermat congruence or a proper divisor drops a candidate. Passing retains it.

Write $Z_B=\prod_{q\in B}(1-1/q)^{-1}$ and $D_B=\prod_{q\in B}(1-\chi(q)/q)^{-1}$ where $\chi(q)$ is the nontrivial character modulo 3. The exact sum of $2/y$ over all eligible $y$ before any cutoff or prime test is $Z_B+D_B/3$, by summing over the two parities of $k$. Subtract the eligible $y\le M$ to bound the tail, then bound its whole path product by $1/(1-\mathrm{tail})$. Include the repeated factors at their worst exponents, $\prod_{q\in B}(1+1/q^2)$.

Starting with $B$ empty, successively add repeated primes in increasing order. At a branch with room for $j$ more primes, let $v_1,\dots,v_j$ be the first $j$ consecutive primes from the lower cutoff. All the still-unseen sources containing at least one additional base have $\sum 2/y$ at most

$$
\frac43 Z_B\left(\prod_{i=1}^{j}(1-1/v_i)^{-1}-1\right).
$$

This follows by summing the permissible parity of $k$ for every new odd part. Along with $\prod_i(1+1/v_i^2)$ it bounds every continuation, even one with fewer than $j$ primes. Once the resulting upper product is below the required abundance, every larger choice of the next prime is covered. Otherwise visit the branch that adds $v_1$ and then advance the cutoff. The routine fails if the finite prime table runs out before the infinite tail is certified.

With 3 absent, $M=2^{18}$ and at most eleven repeated bases, all 23,144 visited sets close below $512/257$. For odd $a\ge7$ with neither 3 nor 5 repeated, include the singleton $4/3$, start at 7, and use $M=2^{16}$. All twelve visited sets with at most two repeated bases close below $256/129$. The dyadic arithmetic rounds every product bound upwards and every subtracted tail term downwards. [Reproducible checker](repeated_support_count.py)

### The first three repeated primes without 3

For any repeated odd prime $p$, the sum after deleting $p$ exceeds $1/20$. After deleting any two distinct repeated odd primes $p,q$, it exceeds $1/128$. If the bases in increasing order start with $p,q,r$ and there are $k$ of them, this gives

$$
5p<27k,\qquad q<20(k-1),\qquad r<128(k-2).
$$

For a chosen subset $C$ let $T$ be the reciprocal sum outside $C$. The two Euler products over the remaining primes are at most $1/(1-T)$ when $T<1$. The non-Mersenne source weight is therefore at most

$$
W=(Z_C+D_C/3)/(1-T)-4/3-\mathbf 1_{5\in C}/25.
$$

The last subtraction removes the label $r=49$. Its odd part in $r+1$ is $25$, so the Euler sum counts it whenever 5 belongs to $C$, while primality excludes it. If 7 belongs to $C$, the Mersenne product loses its factor $64/51$ since 7 cannot also be simple. The repeated components contribute at most $\prod_{q\in C}(1+q^{-2})/(1-T^2)$.

For one deleted prime $p\ge8$, the claim already follows from $H>5/27$. For $p=5,7$ evaluate the new bound at $T=1/20$. For two deleted primes, if the larger is at least 24, the one-prime result gives $1/20-1/24>1/128$. Otherwise the selected primes are among $5,7,11,13,17,19,23$. Direct rational evaluation at $T=1/128$ puts even the closest pair, $5,13$, below $1.996$ after including the binary factor $1+2^{-10}$. These estimates and the three least-prime inequalities have Lean proofs. [Proofs](odd_harmonic.lean), [source-weight inequality](source_mass.lean)

### Removing any eleven repeated bases

Let $B$ be any subset of at most eleven repeated bases and $D=R\setminus B$. The preceding certificate bounds the product from the repeated bases in $B$ and the paths whose source odd part is supported on $B$ by $512/257$. This still holds in the presence of $D$, since the path estimates use only the prime and mod-3 conditions on their later vertices.

If $H_D=\sum_{q\in D}1/q\le\delta=1/1024$, the remaining source labels have $\sum 2/y\le (4/3)Z_B\delta/(1-\delta)$, and the other repeated powers contribute at most $1/(1-\delta^2)$. Bound $Z_B$ by $Z_*$, its value for the first eleven primes starting at 5. Then

$$
\frac{512/257}{(1-\delta^2)(1-(4/3)Z_*\delta/(1-\delta))}<\frac{2}{1+2^{-11}}.
$$

This contradicts the known lower bound $a\ge125$. In particular, if $h$ denotes the total number of repeated odd prime bases, their twelfth smallest is strictly less than $1024(h-11)$. For each fixed $h$, only finitely many choices for the first twelve repeated bases survive. Finiteness with all twelve fixed remains open.

## Two deletions at odd binary exponent

Assume $a\ge7$ is odd and remove one repeated prime $q\ge7$. If 3 is repeated, its contribution alone is $1/3$. If $q\ge22$, the bound follows from $H>1/16$ and $1/16-1/22>1/64$. For $q=7,11,13,17,19$ use the signed Euler bound at $T=1/64$. Omit the Mersenne root 7 when $q=7$. For $q=11,13,19$, subtract respectively the impossible source labels $175,25,721$ from the Euler mass. Their successors are $16\cdot11$, $2\cdot13$, and $2\cdot19^2$. These steps give a Lean proof from the unitary perfect balance. [One-deletion theorem](odd_harmonic.lean), [composite-label lemma](source_mass.lean)

Now remove two repeated primes $7\le p<q$. If $q\ge86$, the remaining mass exceeds $1/64-1/86>1/256$. For the 190 smaller pairs let $C=\{p,q\}$ and suppose the remaining mass is at most $d=1/256$. Enumerate the numbers $y=2^ip^jq^k\le65536$ with $i\ge1$, $j+k>0$, and $y\equiv2\pmod 3$. Subtract every $2/y$ from $(Z_C+D_C/3)/(1-d)-4/3$ to obtain an upper bound $W$ on the weight of unenumerated sources. For each enumerated label with $y-1$ prime and outside $C$, include the three-level path bound at $y-1$. Use $(1-W)^{-1}$ for everything unenumerated. Including the binary, repeated and Mersenne factors gives an upper bound below $1999/1000$ for every pair, contradicting abundance two. The closest pair is $11,19$. [Exact rational enumeration](odd_pair_residual.py)

Lean checks the general cutoff theorem used here, including the removal of enumerated labels, the finite-depth successor bounds, and their application to the unitary perfect balance. Lean also verifies all 190 numerical comparisons and derives both the residual inequality and the three ranked bounds from the original definition. Its independent evaluator groups the multipliers from 22 onward into a single bound (indices seven and above), uses the unrestricted path estimate past 10000, and permits every prime candidate passing trial division through 47. [End-to-end Lean certificate](odd_pair_certificate.lean). The count-only two-repeat exclusion already appears in the reduction and certificate by @billylubanski. [Prior reduction](https://github.com/lefttosolve2/open-math-agents/pull/53060), [prior certificate](https://github.com/lefttosolve2/open-math-agents/pull/58042). [Cutoff theorem](odd_harmonic.lean), [successor weights](odd_path_weights.lean), [Euler mass outside a finite set](source_mass.lean)

## Three deletions at odd binary exponent

For any three repeated primes $7\le p<q<r$ at odd $a\ge7$, the remaining reciprocal sum exceeds $1/4096$. In particular, when neither 3 nor 5 is repeated, the fourth least repeated prime is below $4096(k-3)$. For simple 3 and absent 5, @billylubanski proved the count-only exclusion of exactly three repeated odd primes. The bound here quantifies how much reciprocal mass remains after any three deletions. [Prior reduction](https://github.com/lefttosolve2/open-math-agents/pull/58118), [prior three-repeat proof](https://github.com/lefttosolve2/open-math-agents/pull/64676)

Suppose the remaining sum is at most $d=1/4096$. Then any other prime below 4096 has exponent at most one. In particular 3 is simple because it divides $2^a+1$. There is no component at 5, since a simple 5 would use 3 again in $5+1$. Every simple prime other than 3 is $1\bmod 3$. If $a=7$, there are at most eight odd components, since each contributes at least one factor of 2 to the unitary divisor sum. At most five components are simple. Their successive lower bounds are $3,7,13,19,25$, and a repeated component contributes at most $50/49$. Replacing a repeated-component bound by any of those five simple-component bounds increases the product. Thus even including $1+2^{-7}$ the total is below $1.924$. For $a\ge9$ the binary factor is at most $513/512$.

If $r\ge274$, the two-deletion theorem gives $1/256-1/274>1/4096$. For smaller $r$, put $C=\{p,q,r\}$. Use the exact infinite source mass and the finite path bounds described above. The unselected bases increase the simple path product by at most $(1-(4/3)Z_C d/(1-d))^{-1}$ and the repeated product by at most $(1-d^2)^{-1}$. If 13 is selected but 7 is not, the path at 7 cannot go through the repeated prime 13. Its next possible vertex is at least 55, so its factor is at most $(8/7)(56/54)$.

The closest triple is $11,17,19$. The exponents of 11 and 17 are even, since 3 already divides the binary seed. An exponent at 17 congruent to 2 modulo 4 would force $5\mid17^2+1\mid17^{e_{17}}+1$. An odd exponent at 19 also forces 5. If $e_{19}=2\bmod4$, then $181\mid19^{e_{19}}+1$. The simple component at 181 forces both 7 and 13 through $182=2\cdot7\cdot13$. The components at 13 and 181 would both use 7, contradicting its simplicity. Thus $e_{17}$ and $e_{19}$ are multiples of four. If $e_{11}=2\bmod4$, then $61\mid11^{e_{11}}+1$. The simple prime 61 cannot supply another odd component, since its only occurrence is used there. Its sole odd parent is 31; their complete path contributes exactly $64/61$. In the other case $e_{11}\ge4$.

The cutoff 1024 covers 26,234 of the 26,235 triples. The cutoff 524,288 covers the remaining triple. The largest upper bound including all factors is below $1.9999$. The triple argument uses the proved two-deletion Lean theorem, the valuation reasoning above and a separate outward-rounded rational computation. The restrictions at 17 and 19 now have a Lean proof. [Formal exponent restrictions](forced_components.lean) [Reproducible triple certificate](odd_triple_residual.py)

## The sole repeated base 5

Let $5^e\parallel n$ with $a$ odd. Then $e$ is even since 3 is simple. If $e\equiv2\pmod4$, the prime 13 divides $5^e+1$, so 13 is simple and has no simple successor. Its only simple parent is 7, giving the complete path $7,13$ with product $16/13$.

Run the path bound on $r=2^k5^j-1$ for $1\le k\le36$ and $0\le j\le16$, using $16/13$ at 7 and three explicit levels for other roots below 1000. All missing sources together have $\sum 2/(r+1)\le2((5/4)2^{-36}+1/(4\cdot5^{16}))$ by geometric summation. Including 3 and the repeated factor at its maximum for $e\ge6$ gives an odd product below $199/100<1024/513$. Thus $a\ge9$ is impossible in this exponent class. The recorded upstream proofs already settle the corresponding large-exponent step and the $e=2$ odd branch. The upstream sieve by @adammcarter excludes $e=4$ for odd $a$ and every other even $e$ from 6 through 283. The smaller odd binary exponents follow from the published small-exponent classification. [Exact computation](odd_binary_sources.py), [large-exponent step by @keithtyser](https://github.com/lefttosolve2/open-math-agents/pull/58394), [square case by @aroth01](https://github.com/lefttosolve2/open-math-agents/pull/19295)

The reciprocal-mass theorems for odd $a$ and for $3\nmid n$ have complete Lean proofs starting from `Erdos1052.IsUnitaryPerfect`. They use @adammcarter’s checked balance, path decomposition, Mersenne bound and lower bound for the binary exponent without 3. The Euler product handles arbitrary finite sets of repeated bases. The signed character modulo 3 gives the exact infinite dyadic mass, including the tail used by the support count. [Formal harmonic bounds](odd_harmonic.lean), [formal Euler product and source bounds](source_mass.lean)

To replay in the pinned formal-conjectures environment, compile `source_mass.lean` as `OMASourceMass` and `odd_path_weights.lean` as `OMAOddPathWeights`. Then compile `odd_harmonic.lean` as `OMAOddHarmonic` with its imported OMA reductions available, followed by `odd_pair_certificate.lean`. The harmonic and least-prime theorems use only `propext`, `Classical.choice` and `Quot.sound`. The twelve-repeated-prime count uses the finite Python enumeration. An independent replay with unreduced-range branching and exact fractions closed 37,143 sets.
