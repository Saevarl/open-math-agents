# A second large prime divisor of a unitary perfect number

Let $n$ be unitary perfect and $a=v_2(n)$. As $a$ tends to infinity, its
second-largest prime divisor is at least $(1/2-o(1))a\log a$. More precisely,
one prime above this scale comes from $2^a+1$ and another divides an odd
component's successor but does not divide $2^a+1$.

Let $w_p=v_2(p^{v_p(n)}+1)$ for odd $p\mid n$. For the prime divisors of
$2^a+1$ one has $w_p\le2$. Indeed, if $p\equiv7\pmod8$, then 2 is a square
and $-1$ a nonsquare modulo $p$, contradicting $2^a\equiv-1\pmod p$.
For the remaining residues $v_2(p+1)\le2$, and $w_p\le v_2(p+1)$.
The excluded residue, the bound on $w_p$, and the total binary
valuation supplied outside the seed up to the loss of two per seed prime
are checked in Lean.
[Lean proof](seed_primes.lean)

For $x>2$, set $T=\{p\mid n:p>x,\ p\nmid 2^a+1\}$. The following finite
inequality uses the full binary balance and the product of the distinct
prime factors of the seed above $x$.

$$
\sum_{p\in T}w_p\ \ge\ a+1-\sum_{2<p\le x,\ p\text{ prime}}v_2(p+1)
-2\frac{\log(2^a+1)}{\log x}.
$$

The prime sum is asymptotic to $2x/\log x$. Consequently, at
$x=(1/2-\varepsilon)a\log a$, with $0<\varepsilon<1/2$ fixed,
the left side is at least $(2\varepsilon-o(1))a$. In particular $T$ is
nonempty. Also $\prod_{p\in T}(p+1)\ge2^{(2\varepsilon-o(1))a}$, so if
there are only $t$ such primes then the largest is at least
$2^{(2\varepsilon-o(1))a/t}-1$. The mean estimate follows by expanding
$v_2(p+1)$ over progressions $-1\bmod 2^j$, using the prime number
theorem for fixed $j$, Brun–Titchmarsh up to $2^j\le\sqrt x$, and an
elementary count thereafter. [Mean estimate and references](binary_valuation_scales.md)

Independently, Stewart's Theorem 1.1 applied to $\Phi_{2a}(2,1)$ gives a
prime divisor of $2^a+1$ exceeding
$2a\exp(\log(2a)/(104\log\log(2a)))$ for sufficiently large $a$. These
two prime divisors are distinct. The asymptotic allows the binary exponent
and both primes to increase. [Stewart's theorem](https://doi.org/10.1007/s11511-013-0105-y)

There is a rank version. Fix $B>0$. For each odd divisor $t$ of $a$ with
$t\le(\log a)^B$, apply Stewart at $2a/t$. For sufficiently large $a$ the
resulting prime exceeds $a\log a$ uniformly over these $t$, since the
exponential factor eventually exceeds every fixed power of $\log a$.
It divides $2^a+1$ since $t$ is odd. Its order is exactly $2a/t$,
since the prime exceeds the cyclotomic index. Distinct $t$ therefore give
distinct large seed primes, and the nonseed prime above is additional.
[Primitive-divisor criterion and its application here](binary_valuation_scales.md)

For a concrete consequence at the binary exponents in the $3^7$ branch,
the sum of $v_2(p+1)$ over odd primes $p\le562$ equals 204. Each seed
prime above 562 exceeds $2^9$, so their number is at most $a/9$.
For $a\ge262$ the binary contribution at primes above 562 outside the
seed is at least $a+1-204-2a/9>0$. In the $3^7$-only family such a prime
must divide $r+1$ for a simple odd prime $r$, since $3^7+1=4\cdot547$.
Thus there is a pair of odd primes $p,r$ with $p>562$ and $r\ge2p-1$.

## A finite certificate with an unrestricted largest prime

For a sixth unitary perfect number the largest prime divisor must exceed
1048576 and the second-largest must exceed 672. The first assertion is
an exhaustive finite-prime-support calculation. For the second, assume
that the sole prime $Q>P=672$ is at least $K=1048576$. There is no bound
on $Q$ or its exponent in this assumption. [First assertion and exact
certificate](smooth_support.md)

Call a row $(p,e)$ regular when $p\le P$ and $p^e+1$ is supported on primes
at most $P$. The list for each $p$ is computed using the local valuation
identity. Every other small component sends a factor to $Q$.

**If $Q\mid 2^a+1$**, its binary contribution is at most two. Thus
$a\le1+\sum_{2<p\le P} v_2(p+1)=240$. For each such $a$, remove all
small-prime factors from $2^a+1$. The residue must be a positive power
of $Q$. Enumerate *all* its integer roots at least $K$, including the
residue itself. A failed Fermat test proves that the proposed base is composite. For the 24 candidates left, test whether $Q^f+1$ is
$P$-smooth for any $f\ge v_Q(2^a+1)$. The complete test is the same
local divisibility bound used to enumerate regular rows. No candidate
passes. This exclusion uses no probabilistic primality assumption.

**If $2^a+1$ is $P$-smooth**, its row is regular. Let $M$ be the product
of all regular components and $u=\sigma^*(M)$, where $\sigma^*$ is the unitary
divisor sum. Every residual component $X$ has $X\ge Q-1$. These components
are $Q^{v_Q(n)}$ and the small sources that hit $Q$. The valuation at $Q$
requires at least one such source. If there are $r$ residual
components, then

$$
0< 1-\frac{u}{2M}
=1-\prod_X\left(1-\frac1{X+1}\right)
\le \sum_X\frac1{X+1}\le\frac rQ.
$$

Enumerate regular choices in increasing prime order. A chosen odd row pays
$w_p$ binary units. Every small prime hit by a chosen row and already
passed over must eventually be present with a nonregular row. Reserve
one unit for each of these, at least one unit for a small nonregular
source, and one more for $Q$. Dynamic programming over the remaining
binary units maximizes the product of the remaining regular abundancy
factors, permitting either no row or one row at each prime. Discard a
branch if even this upper bound violates the displayed inequality at $Q=K$.
For $r$ use the smaller of the number of unscheduled binary units and one
plus the number of small primes not already selected. Also discard rows
that overpay any already selected prime. A compulsory future prime $q$ with
current input $j$ costs at least one unit and can contribute at most $1+q^{-j}$
to the regular product. Applying this upper bound to a subset of the compulsory
primes and spending the residual units in the same table gives an additional
valid pruning test.

At a surviving complete core put $U=\lfloor 2Mr/(2M-u)\rfloor$, using
the upper bound on $r$. For clarity, a general finite bound on the
exponent of a missing small prime $p$ is as follows. There are at most
$k=\min(\pi(P)+1,a+2)$ prime bases, all at most $U$. For any base $s$,
write $e=e_s$. The local valuation bound gives
$s^e+1\le e\,s^{2+kU}$, since each odd receiving prime $t$ contributes
at most $(s+1)^{(t-1)/2}$ apart from its share of $e$, and $s+1\le s^2$.
For $e\ge4$ we have $e\le 2^{e/2}$, hence $e\le4+2kU$ for all rows.
At the missing odd $p$ the incoming valuation bound gives the following inequality.

$$
p^{e_p}\le
\left(\prod_{s\le P,\ s\text{ prime},\ s\ne p}p^{v_p(s^{p-1}-1)}\right)
 (U+1)^{(p-1)/2}(4+2kU)^k .
$$

The last factor bounds the product of all exponents. Enumerate $p^e$ up
to this integer bound and remove the small primes from $p^e+1$. For a
nonregular row the result must be a power of $Q$. Intersect the sets of
possible roots from all compulsory missing small primes. If there are
none compulsory, take their union over the unused bases since some small
row must hit $Q$.

At $P=672$ the regular search visits 218566 states. All 22 surviving cores
have empty exterior-prime intersections. As a smaller cross-check, at $P=503$
the regular search visits 98121 states. The only surviving
core has $a=18$, $Q\le2521904$, and compulsory nonregular bases
$17,29,37,61,109,199$. Their candidate sets have empty intersection.
The reference script verifies both cases with integer arithmetic.
[Certificate](second_prime.py)

```sh
python3 research/Erdos1052/second_prime.py 672 1048576
```

The asymptotic argument and the finite second-prime search are written
mathematics with executable certificates for the finite arithmetic. The
residue and valuation lemma above has a Lean kernel proof.

The complete run at $P=1000$ and $K=1048576$ also closes. The binary-source case tested 26 candidates at exponents through 331. The regular-row search visited 1,063,291,383 nodes and left 187,241 cores for the exterior-prime intersection check. All intersections exclude the exterior prime. Combined with the independently verified largest-prime bound, **the second-largest prime factor of any sixth unitary perfect number must exceed 1000**. A separate computation proves that at least one prime above 1000 is outside the binary successor. [Second-prime checker](second_prime.py) [Outside-seed classification](outside_seed.md)

```sh
python3 research/Erdos1052/second_prime.py 1000 1048576
```
