# A reciprocal-sum bound across all prime-factor patterns

Let $n$ be unitary perfect and $a=v_2(n)\ge7$. Form the set $E$ of prime divisors other than 2 and 3 which either divide $n$ repeatedly or are $2\bmod3$. Put $H=\sum_{p\in E}1/p$. Then $H>1/14$, without a parity assumption on $a$ or a restriction on $v_3(n)$. In particular $E$ has a prime smaller than $14|E|$.

When $9\mid n$, removal of any one element of $E$ leaves reciprocal sum greater than $1/96$, and removal of any two distinct elements leaves more than $1/512$. The three least elements then satisfy $p<10|E|$, $q<96(|E|-1)$ and $r<512(|E|-2)$. When 3 is the only repeated odd prime, all three are simple primes congruent to 2 modulo 3. The results bound prime sizes in terms of the count. A uniform upper bound on the count remains open.

Lean proves $H>1/25$ unconditionally at $a\ge7$ and $H>1/10$ when $9\mid n$. The improvements to $1/14$ and the deletion bounds below use a written argument and finite rational certificates. [Lean proofs](odd_harmonic.lean), [arithmetic checks](exceptional_mass.py)

## Separating the simple primes

Remove 3 and all of $E$. The remaining odd prime divisors are simple and $1\bmod3$. Choose a simple parent wherever possible to form increasing paths as in @adammcarter’s decomposition. A root $r$ of these paths has $r+1=2^i u$, $i\ge1$, with $u$ supported on $E$, because $3\nmid r+1$. The pure Mersenne paths have product at most $M<1.321426$ by the signed source enumeration with empty support and cutoff $2^{18}$. For a root with $u>1$ the whole path has product at most $(r+1)/(r-1)$. The geometric sum over the permitted parity of $i$ bounds their total $\sum 2/(r+1)$ by $(4/3)H/(1-H)$. Each component of $E$ has abundancy at most $(1-1/p)^{-1}$. Thus if $3\mid n$ and $H<3/7$,
$$
2(1-7H/3)\le (1+2^{-a})(1+3^{-v_3(n)})M.
$$
The formal proof uses the larger rational bound $168/125$ for $M$. If 3 is absent, the earlier Lean bound for the repeated bases gives $H>5/27$. [Source sums](source_mass.lean), [Mersenne and successor estimates](odd_binary_sources.md)

For a chosen simple $b\in E$, at most one root has $b\mid r+1$, since $v_b(n)=1$. Assign any root involving a chosen simple prime to one such prime. This gives distinct assignments. Its first prime $r=mb-1$ has $m=4\bmod6$, since $r=1\bmod3$, $b=2\bmod3$ and $m$ is even. The component at $b$ and its assigned path therefore cost at most
$$
(1+1/b)\frac{4b}{4b-2}=\frac{1+1/b}{1-1/(2b)}.
$$
The arithmetic certificate tightens this by trying $m=4,10,\ldots,106$ with the depth-three path cap, and bounding all $m\ge112$ together.

For $v_3(n)=1$, at most one simple odd prime $b\equiv2\bmod3$ can occur, since each such $b+1$ uses a factor of 3. Set $h=1/b$ if it occurs and $h=0$ otherwise. All other members of $E$ repeat. If their reciprocal sum is $T$, their components and remaining non-Mersenne paths cost at most $1/[(1+T)(1-7T/3)]$ by the repeated-power estimate. Suppose $H\le d=1/14$. The latter cost increases with $T$, so replace $T$ by $d-h$. With $U=(129/128)(4/3)M$, it suffices to verify
$$
U(1+h)<2(1-h/2)(1+d-h)(1-7(d-h)/3),\qquad 0\le h\le d .
$$
The right side minus the left side is concave on this interval. Half its second derivative is $-6-14d/3+7h<0$. The endpoint inequalities are exact rational comparisons in the certificate. The previously established bounds for $3\nmid n$ and $9\mid n$ handle the other cases.

## Removing up to two primes when 3 repeats

Choose up to two elements of $E$. Charge the selected simple primes by the separate path bounds above. Let $C$ be the selected repeated primes, let $D$ contain all unselected members of $E$, and suppose $\sum_{p\in D}1/p\le d$. Put $Z_C=\prod_{p\in C}(1-1/p)^{-1}$. Enumerate sources supported on $C$ through $2^{18}$ and bound the exact remaining parity-eligible tail as in the previous calculation. The separate factors for all members of $D$ and the still-unassigned paths involving $D$ cost at most
$$
\frac{1}{1-(1+(4/3)Z_C)d}.
$$
Indeed the component product is at most $1/(1-d)$ and the additional source weight is at most $(4/3)Z_Cd/(1-d)$. The estimate also covers a source divisible by more than one distinguished simple prime, since it is charged only once.

At $v_3(n)=2$, $3^2+1=10$ forces 5. For $d<1/5$ it is among the selected members. If simple, its only occurrence in a successor is already spent on $3^2+1$, so charge only $6/5$. At $v_3(n)=3$, the component $3^3+1=28$ forces 7. Unless 7 was selected as repeated it is simple, since $d<1/7$. Its Mersenne path then ends at 7 and contributes $8/7$. For all $v_3(n)\ge4$ use the factor $82/81$ without further restrictions.

For one deletion a prime at least 16 costs at most $1/16$ against $H>1/10$. For two deletions a largest prime at least 120 costs at most $1/120$ against the one-deletion bound. The 2,664 remaining two-deletion comparisons include all assignments of simple or repeated type and the three regimes for $v_3(n)$. Their upper abundancy bounds are below $1.99723$. A second implementation enumerating the source divisors as integers and using exact fractions gives the same bounds for all 2,664 cases.

## The exponents 2, 3 and 4 at 3

Let $D$ now consist just of the other repeated odd primes. For $v_3(n)=2$ the sum over $D$ exceeds $1/256$. For $v_3(n)=3$ or $4$ it exceeds $1/80$. These bounds hold for all $a\ge7$ even if there are arbitrarily many other repeated primes.

To see this, assume the corresponding mass is at most $d$. All forced odd primes below $1/d$ other than 3 are simple if present. Charge every simple $b\equiv2\bmod3$ separately. The cost of $D$ and its new paths is now at most $[(1-d^2)(1-(4/3)d/(1-d))]^{-1}$, using the square-power estimate.

When $v_3(n)=2$, the simple 5 is spent on 10 and consumes one factor of 3 through 6. At most one other simple prime $2\bmod3$ occurs, and its path cost is at most the bound at 11. When $v_3(n)=3$, the Mersenne path at 7 terminates on account of 28. At most three bad simple primes can occur. If 17 is one of them, it uses two factors of 3 through 18 and there is at most one other. Otherwise the three path bounds are at most those for 5, 11, and the worst prime starting at 23. For the latter try 23 and 29, then use the decreasing coarse bound starting at 41. When $v_3(n)=4$, the simple 41 is spent on 82 and itself spends 7 through 42. It uses one factor of 3, leaving the same three-factor budget. The factor $(82/81)(42/41)=28/27$ explains why the last two numerical bounds agree. [Exact comparisons](exceptional_mass.py)

## How small an exceptional prime must occur

There are absolute constants $C,B>0$ such that the least element of $E$ is at most $C(\log(3+a))^B$ for every unitary perfect number with $a\ge7$. If $9\mid n$, the same assertion holds for the third least element of $E$. If $v_3(n)$ is 2, 3 or 4, it also holds for the least repeated odd prime other than 3. Here the constants may be enlarged to cover all three assertions.

Let $L$ be the prime whose size is being bounded. We may take $L>120$. The product of the binary factor and the odd component abundancies from primes below $L$ is at most $2-c$ for an absolute $c>0$. For the least member of $E$, the only prime below $L$ to allow separately is 3. Every other odd component there is simple and $1\bmod3$. Each odd prime divisor of its successor is smaller, and 3 cannot divide that successor. Thus the paths formed using only the primes below $L$ have Mersenne roots and product at most $M$. Even $(129/128)(4/3)M$ is below $1.78$.

For the third member of $E$ when 3 repeats, there are only two earlier exceptions. Apply the same product caps as in the two-deletion certificate to this prefix. All parents of a prefix vertex are smaller than it, and each saturation at 5 or 7 used in the table is already valid. If a selected prime is at least 120, its reciprocal fits in the one-deletion budget. If the remaining prime is at least 16, their total fits in the zero-deletion budget. The three counts in the certificate each give a uniform strict gap. For the least repeated prime other than 3 when $v_3(n)=2,3,4$, the prefix has no other repeated component. The corresponding three-factor budget argument above gives the uniform gap. Factors from the omitted primes may be discarded for these prefix upper bounds.

Repeated components based at primes at least $L$ contribute at most $\sum_{j\ge L}j^{-2}=O(1/L)$ to the log abundancy. Since the full abundancy is two, the simple primes $p\ge L$ dividing $n$ have $\sum 1/p\ge\eta$ for some absolute $\eta>0$ and all sufficiently large $L$.

The sum of reciprocals of the prime divisors of $n$ below $L$ is bounded by an absolute constant. Indeed there are at most two repeated bases in this prefix besides 3, while the simple primes satisfy $\sum_{p\parallel n}1/p\le2\log2$ by $\log(1+1/p)\ge1/(2p)$ and the abundancy identity. For $x\ge L$, sieve the simple primes dividing $n$ in $[L,x]$. They avoid $-1$ modulo every odd prime $l<L$ not dividing $n$, since $p+1\mid2n$. The reciprocal mass of the lost sieve moduli is bounded by the preceding constant. The arithmetic large sieve therefore gives
$$
N(x)\ll \frac{x}{\log x\log L}.
$$
The denominator calculation is the same as in the earlier small-prime bound, with an absolute bound on the mass of the omitted moduli in place of a bound on their number. [Detailed sieve calculation](small_odd_prime_factors.md#sieve-for-the-primes-occurring-to-the-first-power), [Montgomery’s inequality, Theorem 1](https://ecroot.math.gatech.edu/gallagher.pdf), [prime harmonic estimate](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

There are at most $a+1$ odd prime divisors by the binary valuation of the unitary balance. At $X=2(a+1)/\eta$ their reciprocal contribution above $X$ is at most $\eta/2$. Partial summation through $X$ gives
$$
\eta/2 \ll \frac{1+\log(\log X/\log L)}{\log L}.
$$
This implies $\log X\gg L^b\log L$ for some absolute $b>0$, proving the asserted bounds. In particular it would suffice for full finiteness to prove that $a$ is bounded by a fixed polynomial in the least exceptional prime. The resulting composition bounds $a$ by a power of $\log(3+a)$. The polynomial bound is open. This sieve argument has not been formalized in Lean.
