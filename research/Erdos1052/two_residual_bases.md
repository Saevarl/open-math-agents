# Unitary perfect numbers with at most two primes in the odd quotient

Write a unitary perfect number as $n=2^a m$ with $m$ odd. The binary successor $B=2^a+1$ divides $m$. Put $Q=m/B$ and let $\omega(1)=0$.

**The unitary perfect numbers satisfying $\omega(Q)\le2$ are exactly $6,60,90,87360$.** Their quotients $Q$ are respectively $1,3,15,21$. The multiplicities in $Q$, the number of prime factors of $B$, and their multiplicities in $n$ are unrestricted.

More generally, for $a\ge7$ and any one odd prime $q$,
$$
\sum_{p\mid Q,\ p\ne q}\frac1p>\frac1{1024}.
$$
The sum counts distinct primes. Consequently if $Q$ has at most $K$ distinct prime factors, $K\ge2$, then at least two of them are strictly below $1024(K-1)$: take $q$ to be the least one and use the sum to bound the second. This statement controls distinct bases even when a single base can occur many times. The earlier determinant bound controls the product after deleting individual occurrences. [Odd-row product bound](odd_row_mass.md)

## Inverse abundancy product

Let $x=p^{v_p(n)}$ range over the odd prime-power components. The unitary identity gives
$$
P=\prod_x \left(1-\frac1{x+1}\right)=\frac{1+2^{-a}}2.
$$
Every odd factor of $x+1$ divides $Q$. Call each prime divisor of $B$ a seed. Every nonseed base divides $Q$. The binary part of a seed row $x+1$ is either two or four. In particular the only possible seed component with purely binary successor is $3$. All the components $x$ are distinct, so each integer $x+1$ can occur at most once. The use of smooth shifted prime powers in an abundancy estimate is related to Yamada's proof for odd unitary superperfect numbers. [Seed valuation lemma](seed_primes.lean) [Yamada, Section 2](https://mathematica-pannonica.ttk.pte.hu/articles/mp19-1/MP19-1%282008%29pp037-047.pdf)

Write $D=\{p:p\mid Q,\ p\ne q\}$ and $H=\sum_{p\in D}1/p$. Assume $H\le1/1024$. Nonseed components other than $q$ contribute reciprocal product at least $1-H$. Among the seed rows, those divisible by a member of $D$ have reciprocal sum $T=\sum 1/(x+1)$ at most
$$
\left(\frac12+\frac14\right)\frac1{1-1/q}
\left(\prod_{p\in D}(1-1/p)^{-1}-1\right)
\le\frac98\frac H{1-H}.
$$
This follows by summing over allowed binary powers, arbitrary $q$-powers, and all products of members of $D$ except 1. We used $\prod(1-u_i)\ge1-\sum u_i$ for $0\le u_i\le1$. The product contribution of these seed rows is at least $1-T$.

The remaining seed successors with an odd factor have the form $2q^j$ or $4q^j$ for $j\ge1$. Their reciprocal sum is at most $3/[4(q-1)]$. Two bounds cover the remaining components.

* If $q\ge5$, allowing one component at $q$ costs a product factor of at least $5/6$. Allowing the pure seed at 3 costs at least $3/4$. The remaining clean seed rows have product at least $1-3/16=13/16$. Thus the product before the two losses $H,T$ is at least $65/128$.
* If $q=3$, account for the component at 3 once, using the lower bound $3/4$ for its factor. There is no further pure seed. The two candidate successors 6 and 12 cannot both occur among seed rows: $5\mid2^a+1$ forces $a\equiv2\pmod4$, whereas $11\mid2^a+1$ forces $a\equiv5\pmod{10}$. The reciprocal sum is at most $3/8-1/12=7/24$. This gives a product of at least $(3/4)(17/24)=17/32$ before the two losses.

In applying these estimates a component accounted for separately, such as the base $q$, can be excluded from all later groups. Using larger candidate sets for the lower product bounds is harmless. In either case $P\ge65/128-H-T>129/256$ since $H+T<3/1024$. This contradicts the exact value for $a\ge7$. [Lean arithmetic](two_residual_bases.lean)

## Bounding the binary exponent and checking the remaining equations

If $\omega(Q)\le2$ and $a\ge7$, the reciprocal estimate requires two primes and puts each strictly below 1024. A nonseed row has binary weight at most $v_2(p+1)\le10$ for such a base $p$. There are at most two nonseeds. Taking the binary valuation of the unitary identity gives
$$
a+1\le2\omega(B)+20.
$$
There are only five odd primes below 16. From $16^{\max(0,\omega(B)-5)}\le B<2^{a+1}$ we get $\omega(B)\le5+(a+1)/4$, whence $a\le59$. For $1\le a\le6$ the computation allows arbitrary prime bases.

For each $a$ fix the components at $2$ and at every seed except a chosen subset of at most two. Members of the chosen subset must receive a strictly higher exponent than in $B$. Every unknown component either raises one of those seed exponents or has a nonseed base, so there are at most two altogether. If $U=2\prod x$ and $V=\prod(x+1)$ over the fixed components, the remaining abundancy is $U/V$. With no unknown component require $U=V$; with one require $x=V/(U-V)$. With two, in order $x<y$, require $U>V$ and use
$$
x\le\frac{3V}{U-V},\qquad ((U-V)x-V)y=V(x+1).
$$
The first inequality follows from $(1+1/x)(1+1/y)\le1+3/x$. Enumerate the possible first prime powers and test the second by exact division. Check that the bases are distinct and their intersection with the seed set is the chosen subset. The checker verifies the cached primality certificates for the binary factors and rechecks the unitary identity for every result. Its complete output is $[6,60,90,87360]$. [Exact enumeration](two_residual_bases.py) [Lean completion identity](two_residual_bases.lean) [Binary factor certificates](binary_seeds_195.json)

The reciprocal estimate leaves open a third distinct prime in $Q$ with unbounded base and exponent. The full finiteness question also permits the number of distinct primes to grow.
