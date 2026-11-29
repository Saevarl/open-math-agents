# Odd binary exponents and primes two modulo three

Let $n=2^a BQ$ be unitary perfect, with $a$ odd and $B=2^a+1$. Write $C$ for the excess product. Put $S=\{q:q\mid a,\ q\text{ prime},\ q\equiv2\pmod3\}$, and let $I$ be the set of odd primes $p\mid B$ with $p\equiv2\pmod3$ and $v_p(C)$ odd. If $S$ is nonempty, then
$$
 1+\sum_{q\in S}(v_q(a)-1)\ \le\ v_3(C)+|I|.
$$
If $3\nmid C$, each $q\in S$ starts an increasing path ending at a prime of $I$. In particular, when $I$ is empty and $3\nmid C$, every prime divisor of $a$ is three or one modulo three. These conclusions allow arbitrarily many raised primes and unrestricted exponents. [Excess product and successor identity](raised_forest.md)

## A witness for each prime power in the exponent

For $q\in S$ and $1\le j\le v_q(a)$ let $A=2^{q^{j-1}}$ and $U=(A^q+1)/(A+1)$. The quotient is the integer $\sum_{i=0}^{q-1}(-A)^i$. Since $A\equiv-1\pmod3$, the sum is $q\equiv2\pmod3$. Some prime $p\equiv2\pmod3$ occurs to odd exponent in $U$. The quotient is odd, and $p\ne q$ because $2^{q^j}\equiv2\pmod q$ by repeated applications of Fermat's theorem. If $p\mid A+1$, the same sum is $q\bmod p$, impossible. Thus this prime occurs to odd exponent in $2^{q^j}+1$ itself.

The order of two modulo $p$ divides $2q^j$ but does not divide $q^j$. If it divided $2q^{j-1}$, then $A=\pm1\bmod p$. The equation $A^q=-1$ forces $A=-1$, already excluded. Therefore the order is exactly $2q^j$. In particular $p\ge2q^j+1$, and distinct pairs $(q,j)$ give distinct witnesses. The case $j=1$ already gives a short proof about the largest prime of $S$. Lean checks this case, the larger terminal prime, and the forced odd increment at a larger seed for the original unitary-perfect predicate when three is unraised. [Lean theorems](odd_exponent_witness.lean)

Choose one witness per pair and draw $q\to p$. Every vertex has indegree at most one. Every edge increases its vertex, and each $q\in S$ has outdegree $v_q(a)$. The resulting nonempty finite graph is a forest. Its terminal vertices lie outside $S$, and their number is the number of roots plus $\sum_{q\in S}(v_q(a)-1)$, by counting edges. At a terminal $p$ one has $p\nmid a$. Since $a/q^j$ is odd, lifting the exponent gives
$$
 v_p(2^a+1)=v_p(2^{q^j}+1)+v_p(a/q^j)=v_p(2^{q^j}+1).
$$
This valuation is odd. If the increment $v_p(C)$ is odd, charge $p$ to $I$. Otherwise its full exponent in $n$ is odd, so its successor supplies a three. Distinct such terminals use distinct occurrences of three in the product of odd successors. That product equals $2^{a+1}Q$, and three divides $B$ at odd $a$, so $v_3(Q)=v_3(C)$. This proves the inequality and the assertion about paths when three has no excess. [Lifting formula](coprime_seed.lean)

If $C=r^k$ with $r\ne3$ and $S$ is nonempty, the forest has just one terminal, namely $r$. Along this single path each $q\in S$ has exponent one in $a$, and each successive prime $p$ on the path has binary order $2q$ for its predecessor $q$. When $r=5$, five is never a seed at odd $a$ because its binary order is four. Thus $S$ is empty in that case.

In fact, if $C=5^j$ and $a$ is odd, **every prime divisor of $a$ is one modulo three**. It remains to exclude three. The small-exponent enumeration below excludes all such solutions at $a<16$. For $a\ge16$, if $3\mid a$ then $v_3(B)=1+v_3(a)\ge2$. Three is unraised, so the simple component 3 is absent. Repeat the odd-exponent search below with five reserved at unrestricted multiplicity and omit the single candidate $x=3$. All 89 states close. In particular the full component at three in any such solution must be exactly 3. [Finite search](single_raised_cases.py)

The modulo-four count gives an exponential lower bound for the excess even when there are arbitrarily many raised primes. [Squarefree layers and return valuations](squarefree_exponent_layers.md)

## The size of the terminal primes

Let $e_q=v_q(a)$, let $L$ denote the terminal set of the forest, and let $S_0$ be its roots. For nonempty $S$, multiplying the inequalities $p>2q^j$ over every edge, and cancelling the internal vertices, gives the pointwise bound
$$
 \prod_{p\in L}p >
 2^{\sum_{q\in S}e_q}
 \prod_{q\in S} q^{e_q(e_q+1)/2-1}\prod_{q\in S_0}q.
$$
When $3\nmid C$, the product on the left divides the product of the distinct primes of $C$. Thus the branching also imposes a lower bound on the size of the excess.

There is an unconditional density consequence allowing any number of raised primes. For all but $o(X)$ odd binary exponents $a\le X$, every unitary perfect number with that exponent satisfies, for any fixed $\epsilon>0$ and sufficiently large $X$,
$$
 v_3(C)+\#\{p\in I:p>2\exp(\sqrt{\log X})\}
 \ \ge\ (1/4-\epsilon)\log\log X .
$$
With no size threshold on $p$, the coefficient improves to $1/2-\epsilon$. The exceptional set counts binary exponents and is independent of the choice of solution.

To see this, for each odd prime $q\equiv2\pmod3$ fix the least witness $f(q)$ for $j=1$. Then $f(q)>2q$ and $f$ is injective. For any $Y$, a prime $Y<q\le X^{1/4}$ dividing $a$ either has $f(q)\mid a$, or gives a distinct terminal above $2Y$. The expected number of matched pairs $q f(q)\mid a$ for a uniform odd $a\le X$ is bounded by $2\sum_q 1/(q f(q))=O(1)$, using a floor bound for positive multiples. In particular, the proportion with more than $\epsilon\log\log X$ matched pairs tends to zero.

The number of primes $q\equiv2\pmod3$ in that interval dividing $a$ has mean $\sum_q 1/q+o(1)$ and variance at most $\sum_q1/q+O(1)$. Indeed divisibility by an odd integer $d$ has probability $1/d+O(1/X)$ in this sample. For two distinct primes use $d=qq'$ and sum the uniform errors over at most $X^{1/2}$ pairs. With $Y=\exp(\sqrt{\log X})$, Mertens' theorem in the progression $2\bmod3$ gives mean $\tfrac14\log\log X+O(1)$. Taking $Y=3$ instead gives $\tfrac12\log\log X+O(1)$. Chebyshev's inequality and the matched-pair bound prove both assertions. [Williams, Mertens' theorem for arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

In particular the odd exponents supporting any solution with bounded $v_3(C)+|I|$ have relative density zero. More generally, take any $Y=Y(X)\to\infty$ with $\log Y=o(\log X)$. The mean in the interval is $\tfrac12\log(\log X/\log Y)+O(1)$ and tends to infinity. For each fixed $K$, all but $o(X)$ odd exponents therefore require $v_3(C)+\#\{p\in I:p>2Y\}>K$. This gives a necessary condition for typical odd exponents even when the excess at every nonseed prime is unrestricted.

## Which primes can be the only raised prime?

**If $C=r^k$, $k\ge1$, then**
$$
 r\in\{3,5,11,17,19,23,41,53,257,641\}.
$$
**At odd $a$ only 3 and 5 remain. For $a\le15$ the only solution with nontrivial prime-power excess is 90.** The ten primes are necessary candidates. The results combine the written arguments with exact Python enumerations. [Arithmetic checker](single_raised_cases.py) [Upper bound $r\le653$](single_raised_prime.md)

For fixed $a$, take the closure of the prime factors of $B$ under factoring $p^{\max(1,v_p(B))}+1$, ignoring two. This is finite because a nonseed simple prime has smaller odd successors. Every possible first raised base occurs in the closure by reachability from two. For each such $r$ the exact default powers at other seed primes are mandatory. Follow their successors outside $r$ recursively. Repeated demand at an unraised target or any demand at an unraised seed rules out the case. The remaining mandatory powers and the component at $r$ cost at least one binary factor each if still missing. At completion check the exact inverse abundancy, binary valuation, mandatory components and presence of a raised power at $r$. For $a=1,\dots,15$ this visits 5,069 states and returns only 90, which has $C=3$. [Support reachability](support_cuts.lean)

For $a\ge16$ odd and $r\ne3$, three is an unraised seed and cannot occur in any odd successor. Thus every candidate supplying three is excluded and three itself is unavailable as a target. The earlier odd-exponent bound $1/r>1/60$ leaves only $r<60$. For odd primes $7\le r<60$ the combined search visits 367 prefix states and rules out every case. [Odd binary bound](squarefree_quotient.md)

For even $a$ and $r\ne3$, the capacity of three in $Q$ is at most one. The full powers at the seed primes multiply to $B$ times the increment at $r$ if $r$ is a seed. If that product is two modulo three, exactly one seed supplies three. Every component supplying three must therefore be a seed. Its value is one modulo $2^{t+1}$ for $t=v_2(a)$ by the order of two at its base, and an unraised simple seed cannot be used as a target. If the product is one modulo three, no seed supplies three, and every marked prime in $B$ must have been corrected at $r$. Thus $M(a)=\{r\}$. The coprime-seed witness gives $r\nmid a$. The seed parity alternatives at $t=1,2,3$ leave only $5,41,17,257$ below 654. For $t\ge4$ put $h=\operatorname{ord}_r(2)/2$. Then $2h<654$, $h\mid a$ with odd quotient and $M(h)=\{r\}$. At $u=2^t$ every mark either equals $r$ or divides $h/u$ by lifting. This gives $t\le8$. The explicit initial marks at $t=4,6,7,8$ all exceed 653. At $t=5$ the mark 641 cannot divide $h/u$, so $r=641$. [Parity alternatives](seed_parity_layers.md) [Initial marks and order proof](single_raised_prime.md)

It remains to test the case where a seed supplies three, for primes outside the displayed list. Split $a$ into twice odd, four times odd, eight times odd and multiples of sixteen. The first three classes have the known seeds $5,17,257$ respectively. Outside $r$, every proper prime power that occurs must be a seed, hence one modulo $2^{t+1}$, using the modulus 32 for the combined final class. In each class discard any three-supplying candidate that fails this congruence and remove every eligible three-supplier from the set of available simple targets. The four searches visit 6,260, 1,748, 1,117 and 1,117 states respectively. All finish without a possible completion.

Both calculations use the single-reserve path bound. At inverse prefix $N/D$, a completed solution requires $2^a=D/(2N-D)$. Test that equality separately. For a proper extension $2^a>D/(2N-D)$ and $a\ge v_2(D)-1$. Round the combined lower bound up in the current exponent class, writing $T$ for its power of two. The denominator $2TN-(T+1)D$ is then positive. If at most $k$ powers of $r$ lie below a proposed cutoff, the new-leaf loss is at most $(4k+3)/b$ at cutoff $b$, and crossing paths cost at most $2|F|/b$ with $F$ the available simple targets. The checker raises $k$ until
$$
 b=1+\left\lfloor\frac{2TN(2|F|+4k+3)}{2TN-(T+1)D}\right\rfloor<r^k .
$$
This makes the proposed bound self-consistent. At fixed $a$ use $T=2^a$ directly. All prefix extensions $x+1=2^i r^j d$ up to the bound are tested, where $d$ is a subset product from $F$. Both $i$ and $j$ are exhausted by multiplication up to the verified bound. [Forest estimates](exterior_gap.md) [Reproducible enumeration](single_raised_cases.py)
