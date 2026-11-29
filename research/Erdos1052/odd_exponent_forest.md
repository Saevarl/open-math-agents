# Odd binary exponents and primes two modulo three

Let $n=2^a BQ$ be unitary perfect, with $a$ odd and $B=2^a+1$. Write $C$ for the excess product. Put $S=\{q:q\mid a,\ q\text{ prime},\ q\equiv2\pmod3\}$, and let $I$ be the set of odd primes $p\mid B$ with $p\equiv2\pmod3$ and $v_p(C)$ odd. If $S$ is nonempty, then
$$
 1+\sum_{q\in S}(v_q(a)-1)\ \le\ v_3(C)+|I|.
$$
If $3\nmid C$, each $q\in S$ starts an increasing path ending at a prime of $I$. In particular, when $I$ is empty and $3\nmid C$, every prime divisor of $a$ is three or one modulo three. These conclusions allow arbitrarily many raised primes and unrestricted exponents. [Excess product and successor identity](raised_forest.md)

## A witness for each prime power in the exponent

For $q\in S$ and $1\le j\le v_q(a)$ let $A=2^{q^{j-1}}$ and $U=(A^q+1)/(A+1)$. The quotient is the integer $\sum_{i=0}^{q-1}(-A)^i$. Since $A\equiv-1\pmod3$, the sum is $q\equiv2\pmod3$. Some prime $p\equiv2\pmod3$ occurs to odd exponent in $U$. The quotient is odd, and $p\ne q$ because $2^{q^j}\equiv2\pmod q$ by repeated applications of Fermat's theorem. If $p\mid A+1$, the same sum is $q\bmod p$, impossible. Thus this prime occurs to odd exponent in $2^{q^j}+1$ itself.

The order of two modulo $p$ divides $2q^j$ but does not divide $q^j$. If it divided $2q^{j-1}$, then $A=\pm1\bmod p$. The equation $A^q=-1$ forces $A=-1$, already excluded. Therefore the order is exactly $2q^j$. In particular $p\ge2q^j+1$, and distinct pairs $(q,j)$ give distinct witnesses. The case $j=1$ already gives a short proof about the largest prime of $S$.

Choose one witness per pair and draw $q\to p$. Every vertex has indegree at most one. Every edge increases its vertex, and each $q\in S$ has outdegree $v_q(a)$. The resulting nonempty finite graph is a forest. Its terminal vertices lie outside $S$, and their number is the number of roots plus $\sum_{q\in S}(v_q(a)-1)$, by counting edges. At a terminal $p$ one has $p\nmid a$. Since $a/q^j$ is odd, lifting the exponent gives
$$
 v_p(2^a+1)=v_p(2^{q^j}+1)+v_p(a/q^j)=v_p(2^{q^j}+1).
$$
This valuation is odd. If the increment $v_p(C)$ is odd, charge $p$ to $I$. Otherwise its full exponent in $n$ is odd, so its successor supplies a three. Distinct such terminals use distinct occurrences of three in the product of odd successors. That product equals $2^{a+1}Q$, and three divides $B$ at odd $a$, so $v_3(Q)=v_3(C)$. This proves the inequality and the assertion about paths when three has no excess. [Lifting formula](coprime_seed.lean)

If $C=r^k$ with $r\ne3$ and $S$ is nonempty, the forest has just one terminal, namely $r$. Along this single path each $q\in S$ has exponent one in $a$, and each successive prime $p$ on the path has binary order $2q$ for its predecessor $q$. When $r=5$, five is never a seed at odd $a$ because its binary order is four. Thus $S$ is empty in that case.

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
