# Unitary perfect numbers with excess product at most 125

Let $n$ be unitary perfect, $a=v_2(n)$, and $B=2^a+1$. For each odd prime $p\mid n$, put $e_p=v_p(n)$ and $b_p=v_p(B)$. Call $p$ a seed if $b_p>0$. Define the excess product
$$
 C=\prod_{p\mid n,\ p\text{ odd}}p^{e_p-\max(1,b_p)}.
$$
The unitary divisor sum gives $B\mid n/2^a$, so all these exponents are nonnegative. A prime dividing $C$ is called raised. In an odd unitary perfect number the unitary divisor sum would have 2-adic valuation one, allowing at most one odd prime power. A single odd prime power has $p^e+1<2p^e$, and one itself has divisor sum one. Thus $a\ge1$.

**The unitary perfect numbers with $C\le125$ are exactly the following five.** Their binary exponents are unrestricted in the classification.

| $n$ | $a$ | $C$ |
|---:|---:|---:|
| 6 | 1 | 1 |
| 60 | 2 | 1 |
| 90 | 1 | 3 |
| 87360 | 6 | 1 |
| 146361946186458562560000 | 18 | 125 |

There is also a bound with arbitrarily many additional raised primes and unrestricted multiplicities. For any unitary divisor $c\mid C$, put $H_c=\sum_{p\mid C/c}1/p$. **If $n$ is outside the first four rows and $c\le79$, then $H_c>2^{-75}$. For $c=3,9,15$ the stronger bound $H_c>1/1024$ holds.** In particular, prescribing those prime powers still leaves a positive minimum reciprocal sum in all the other raised primes.

These results combine the written reduction below with exact exhaustive Python calculations. Lean separately verifies the parity and valuation lemmas used here and a finite search for a raised prime of unrestricted multiplicity at 354689. [Python exhaustion](exterior_gap.py) [Small binary exponents](excess_product.py) [Parity and valuations](seed_parity_layers.md) [Lean finite searches](raised_gap.lean)

## The next odd prime power

Set $Q=n/(2^aB)$. The full odd components $x=p^{e_p}$ satisfy
$$
 \prod_{p\mid BQ}(p^{e_p}+1)=2^{a+1}Q,\qquad
 \prod_{p\mid BQ}\frac{p^{e_p}}{p^{e_p}+1}=\frac{1+2^{-a}}2=P.
$$
Let $R$ consist of the primes dividing $c$, and $J'$ of the primes dividing $C/c$. They are disjoint. For $r\in R$ write $j=v_r(c)$. A seed $r$ has $e_r=b_r+j$ and $v_r(Q)=j$. A nonseed $r$ has $e_r=j+1$ and $v_r(Q)=j+1$. An odd prime outside $R\cup J'$ dividing any odd successor $x+1$ must occur to exponent one in $Q$ and be a simple nonseed component.

Take the full odd components in increasing order. For the prefix already selected, write $V=N/D=\prod x/(x+1)$, let $F$ be the selected simple components still available as targets, and let $f_r$ be the remaining occurrences of $r$ in $Q$. In the forest obtained by deleting edges to raised targets, each surviving target $q$ has a unique supplier with value at least $2q-1$. Along a path whose first remaining component is $y$, the inverse product is at least $1-2/(y+1)$. Join paths from leaves upwards until the first assigned vertex. At most $|F|$ paths can cross the prefix boundary. New leaves have successors $2^i m$, $i\ge1$, supported on raised odd primes. [Path inequality](divisor_paths.lean) [Forest and prefix argument](raised_forest.md)

If the next component is $x$, crossing paths cost at most $2|F|/x$ in inverse product. New leaves with $m=1$ cost at most $4/x$ by the geometric series over $2^i\ge x+1$. Leaves with $m>1$ supported only on $R$ cost at most $2\sum_r f_r/x$, since each consumes at least one remaining occurrence. For leaves with an exterior prime in $m$, sum $2/(2^i m)$ over all eligible pairs. Each pair determines at most one leaf. For $H_c\le 1/L$ the combined cost is at most
$$
 2\prod_{r\in R}(1-1/r)^{-1}
 \left(\prod_{p\in J'}(1-1/p)^{-1}-1\right)
 \le \frac{2}{L-1}\prod_{r\in R}\frac r{r-1}=z.
$$
When $c=C$, take $z=0$. The bounds add because $\prod(1-h_i)\ge1-\sum h_i$ for losses in $[0,1]$.

Assume $2^a\ge T$ and put $P_0=(T+1)/(2T)$. At every state the checker verifies $V(1-z)>P_0$. The prefix alone cannot be a solution. The remaining product gives
$$
 x\le\left\lfloor \frac{V(2|F|+2\sum_r f_r+4)}{V(1-z)-P_0}\right\rfloor .
$$
The checker verifies that this bound is below $2L-1$. Every exterior prime is at least $L$. An exterior component is at least $L^2$ and any successor containing an exterior factor has $x\ge2L-1$. Consequently the next $x+1$ must be $2^i d\prod_{r\in R}r^{h_r}$, with $d$ a subset product from $F$ and $0\le h_r\le f_r$. The recursion visits all such choices in the interval. It discards candidates sharing a factor with $N$, those reducing the inverse product to at most $1/2$, and those that cannot be a prime power. A failed Fermat test certifies compositeness, after which all exact integer powers of an odd base are tested. Passing the Fermat tests only adds an available candidate. New components at reserved bases respect their known exponent bounds. Each supplied simple target is removed from $F$. [Implementation](exterior_gap.py) [Prime-power filter](raised_forest.py)

The seed patterns on $R$ are exhaustive. If the order of two modulo $p$ is even, $p$ is a seed exactly when $a$ is an odd multiple of half that order. An odd order never gives a seed. For known nonseed powers, factor the successor recursively. A second demand at an unraised target, any demand at an unraised seed, or a demand exceeding the reserved capacity rules out the pattern. All surviving required components must be visited in increasing order. Smaller additional components may intervene. Once a required component is next in the required list, the search caps the next candidate at that value. [Order and demand checks](exterior_gap.py)

## Particular seed patterns

* For $c=25$ and seed five, $e_5=b_5+2$. If $b_5=1$, its successor is $126$, containing nine. Three is an unraised nonseed since $a$ is even and $3<L$. This exceeds its capacity. Hence $b_5\ge2$, which implies $5\mid a$ by lifting the exponent. The exponent $a$ is an odd multiple of ten, so $41\mid2^{10}+1$ is an unraised seed and cannot be an odd target. This also applies with exterior primes.
* For $C=81$ and even $a$, the full three-component is $243$, with five available occurrences of three in $Q$. For odd $a$, let $s=v_3(a)$. Then $b_3=1+s$, $e_3=5+s$, and four threes occur in $Q$. For $s=0,1,2,3$ fix the exact component and forbid unraised prime factors of $2^{3^s}+1$ as targets. For $s\ge4$ it suffices to forbid $19,163,87211,135433,272010961$, the prime factors other than three of $2^{81}+1$. The latter branch permits every $e_3\ge5$.
* For $C=85$ and seed 17, $a$ is four times an odd integer, so five is a nonseed. The product of full seed components is $17B\equiv1\bmod3$. Three has capacity at most one, so at most one seed component can be $2\bmod3$, and the product rules out exactly one. Every seed component is therefore $1\bmod3$. Some seed $q\equiv2\bmod3$ has odd $b_q$ and $q\nmid a$. Only 17 can have changed parity, so $q=17$ and $17\nmid a$. Since $v_{17}(2^{16}-1)=1$, lifting the exponent gives $b_{17}=1$. The required component is $289$. [Coprime-seed theorem](coprime_seed.lean)
* For $C=125$, the full five-component is $625$. At a nonseed this follows from the definition and at a seed from the exact valuation at five. Its successor forces the simple components $313,157,79$, in turn. If five is a nonseed and $a$ is odd, three is an unraised seed. If five is a nonseed and $a$ is even, $4\mid a$ and the full seed components multiply to $B\equiv2\bmod3$. At least one seed component supplies three. Three is unraised with capacity at most one, so any component supplying three must be a seed. Its base is $1\bmod8$ because its binary order is divisible by eight. Such a component cannot become an available target. [Exact five valuation](even_excess_five.lean)

With $T=2^{68}$ and $L=2^{75}$, the 80 seed patterns for odd $c\le79$ visit 665,542 states to depth 43. The largest bound is 40,446,647,960,277,463,871. The 57 patterns for exact odd $81\le C\le125$ visit 3,055,691 states to depth 47 with maximum bound 14,605,175,876,070,895,450. For the stronger $1/1024$ bounds set $L=1024$ and take $T=2^7,2^6,2^6$ for $c=3,9,15$ respectively. Their largest bounds are $1451,982,905$, all below 2047.

For $1\le a<a_0=\log_2 T$, assume $\max((2^{a_0-1}+1)c,c^2)<L$. Until the first exterior base is reached from the binary component, each seed component is at most $Bc$, each raised nonseed component is at most $c^2$, and every further unraised nonseed component is a simple prime smaller than its supplier. All seed bases are below $L$. All the displayed bounds are below $L$, so no first exterior prime is reachable. Every base of a unitary perfect number is reachable from two, hence $C=c$. The displayed inequality holds for all of the stated exterior runs. Running the bounded-exponent search for $1\le a\le67$ and $C\le125$ visits 2,136 states and gives precisely the five rows above. For each result the full unitary divisor sum checks directly. [Reachability from two](support_cuts.lean) [Bounded-exponent search](excess_product.py)

To reproduce the calculations, run the following from the repository root with Python assertions enabled and GNU factor on PATH.

~~~sh
python3 research/Erdos1052/exterior_gap.py
python3 research/Erdos1052/excess_product.py 67 125
~~~

## One reserved prime with unbounded multiplicity

Suppose $a\ge60$ and $r=354689$ divides $C$. The sum of the reciprocals of the other raised primes exceeds $2^{-44}$, irrespective of $v_r(C)$. To see this, set $T=2^{60}$, $L=2^{44}$ and $z=2r/((r-1)(L-1))$. Suppose all remaining components are at least $b$. New leaves supported only on $r$ have successors $2^i r^j$, with $j\ge0$. For each $r^j\le b$, the dyadic sum of losses is at most $4/b$. For $r^j>b$ the sum over both indices is at most $3/b$, by $\sum_{i\ge1}2/2^i=2$ and the geometric series in $r^{-1}$. At every visited state take
$$
 b=1+\left\lfloor\frac{V(2|F|+15)}{V(1-z)-P_0}\right\rfloor .
$$
The search checks positivity of the denominator and $b<\min(r^3,2L-1)$. Thus at most three exponents $j$ have $r^j\le b$. The remaining inverse product would then be at least $1-(2|F|+15)/b-z>P_0/V$, contradicting its required value $P/V$. Hence there is another component below $b$. The enumeration allows every power of $r$ in its successor within the bound, and excludes the simple component $r$ because $r$ is raised. The Python search visits 1,119 states with largest cutoff 2,484,282,209,568. An independent Lean enumeration checks all of its finite branches in the kernel. Together with the seed parity alternatives this forces $16\mid a$ whenever $C$ has a single prime divisor at least 32768. [Kernel exhaustion](raised_gap.lean) [Deduction for the binary exponent](seed_parity_layers.md)

An order calculation and an adaptive binary bound strengthen the single-prime result to $r\le653$ whenever $C=r^j$ with $j\ge1$. The finiteness problem still requires control when the excess product and the number of raised primes can both grow. [Single raised prime](single_raised_prime.md) [Erdős problem 1052](https://www.erdosproblems.com/1052)
