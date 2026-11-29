# Odd seed valuations across divisors of the binary exponent

Write $a=v_2(n)$, $B_a=2^a+1$, and $b_p=v_p(B_a)$. For even $a>0$ define
$$
 M(a)=\{p:p\text{ prime},\ p\equiv2\pmod3,\ b_p\text{ odd}\}.
$$

**The cardinality of $M(a)$ is odd and cannot decrease when $a$ is multiplied by any odd integer.** Individual primes can disappear. For example $M(2)=\{5\}$ and $M(10)=\{41\}$. The Lean proof establishes the monotonicity for all multipliers and checks the following three alternatives. [Lean theorems](seed_parity_layers.lean)

| Binary exponent $a$, with $m$ odd | At least one alternative must hold |
|---|---|
| $2m$ | $5\in M(a)$, $41\in M(a)$, or $\lvert M(a)\rvert\ge5$ |
| $4m$ | $17\in M(a)$, $354689\in M(a)$, or $\lvert M(a)\rvert\ge3$ |
| $8m$ | $257\in M(a)$ or $\lvert M(a)\rvert\ge3$ |

For a unitary perfect $n$, let $C$ be its excess product. **If $a$ is four or eight times an odd integer and $C$ is a square, then $3\mid C$.** The multiplicities at all odd primes are unrestricted. Both statements are Lean theorems for the original unitary-perfect predicate. [Proof for unitary perfect numbers](even_excess_five.lean)

## Monotonicity and the numerical alternatives

Reduction of $B_a$ modulo three gives $2\equiv(-1)^{|M(a)|}\pmod3$. On multiplying $a$ by an odd prime $s$, each old seed prime $p$ retains its valuation unless $p=s$, by lifting the exponent. At most one old mark disappears. Both cardinalities are odd, so the new one is at least the old one. Iterate through the factors of the multiplier. [Lifting formula](coprime_seed.lean)

For $a=2m$, if $5\nmid m$, the mark at 5 persists from $B_2$. Otherwise $B_{10}\mid B_a$, and its mark at 41 persists unless $41\mid m/5$. In the latter case $410\mid a$ with odd quotient. The four pairwise coprime divisors $821,10169,43249589,61213422340181$ of $B_{410}$ are each $2\bmod3$ and each is coprime to its complementary divisor. Each contributes a distinct mark. Odd cardinality raises the bound to five.

For $a=4m$ the first two marks in the same argument are 17 at exponent 4 and 354689 at exponent 68. If both divide $m$, then $4\cdot354689=1418756$ divides $a$ with odd quotient. At that exponent both 17 and 964754081 occur exactly once and are $2\bmod3$. I found the latter divisor by testing integers $2\cdot1418756\,k+1$ for the congruence $2^{1418756}\equiv-1$, with $k=340$ giving the stated prime. For $a=8m$, either 257 persists or $2056\mid a$ with odd quotient. The coprime divisors $278174343833594068481$ and $18211911279109580438028380542026088481$ of $B_{2056}$ are both $2\bmod3$ and coprime to their respective complements. FactorDB supplied these last two candidates. The Lean proof verifies the integer divisions, coprimalities and residues directly. [FactorDB entry](https://factordb.com/index.php?query=2%5E2056%2B1) [Checked certificates](seed_parity_layers.lean)

## The divisor graph

There is also a structural bound that applies without an upper limit on $a$. Write $a=2^t A$ with $A$ odd and $t\ge1$. For $p\mid B_a$, let $m_p$ denote the odd part of the multiplicative order of $2$ modulo $p$. That order is $2^{t+1}m_p$, $m_p\mid A$, and $m_p<p$. Put
$$
 E=\{q:q\mid\gcd(a,B_a),\ q\text{ prime},\ q\equiv2\pmod3\}.
$$
On the divisors of $A$ draw the edges $m_q\longrightarrow m_q q^j$ for $q\in E$ and $1\le j\le v_q(A)$. A target determines its incoming edge uniquely, since $q$ is its largest prime factor and $j$ its exact exponent there. The edges increase, so the undirected graph is a forest.

Place one mark at $m_p$ for every $p\in M(a)$, allowing several marks at a vertex. At every divisor $z$,
$$
 \deg(z)\equiv [z=1]+\#\{p\in M(a):m_p=z\}\pmod2.
$$
Indeed, for each $u\mid A$, $p$ occurs in $B_{2^t u}$ exactly when $m_p\mid u$. Its valuation there is $b_p-v_p(A/u)$. Counting the odd valuations at primes $2\bmod3$ modulo two gives
$$
 1\equiv\sum_{p\in M(a)}[m_p\mid u]
       +\sum_{q\in E}[m_q\mid u]\bigl(v_q(A)-v_q(u)\bigr)\pmod2.
$$
Expand $v_q(u)=\sum_{j=1}^{v_q(A)}[q^j\mid u]$. Since $q\nmid m_q$, the products of indicators are exactly the indicators for the edge targets. The functions $[z\mid u]$ on the divisors of $A$ have independent coefficients modulo two, by induction in increasing order of $u$. Equating their coefficients proves the degree formula.

Each terminal vertex reached by an edge is greater than one and has degree one, so it carries a mark. When the forest has edges, the number of such vertices is the number of roots of its nontrivial components plus $\sum_z\max(0,\operatorname{outdeg}(z)-1)$. Multiple edges starting at one $m_q$ account for at least $v_q(A)-1$ in that sum, also when several $q$ have the same $m_q$. Consequently
$$
 1+\sum_{q\in E}\bigl(v_q(a)-1\bigr)\le |M(a)|.
$$
The empty-edge case follows from odd cardinality. If $M(a)=\{r\}$, the edges form just one path from $1$ to $m_r$, possibly of length zero. Any other nontrivial tree would require two more odd-degree vertices, and a branch in a tree requires at least three leaves. Thus every $q\in E$ occurs just once in $a$, and $m_r$ is the product of all these $q$. In increasing order, each $m_q$ is the product of its predecessors on the path. This graph argument is a written proof. The monotonicity theorem above has a separate kernel proof.

## Consequences of the successor identity

For a unitary perfect $n$, the full exponent at a seed $p$ is $b_p+v_p(C)$. Every $p\in M(a)$ with even $v_p(C)$ has an odd full exponent and supplies a three through its odd-component successor. Across the product of successors there are only $v_3(n)$ occurrences available. Since $3\nmid B_a$ at even $a$, we obtain
$$
 |M(a)|\le v_3(n)+\#\{p\in M(a):v_p(C)\text{ odd}\}
 \le 1+v_3(C)+\#\{p\in M(a):v_p(C)\text{ odd}\}.
$$
Combining this with the forest lower bound controls the total of $v_q(a)-1$ over $E$ directly by the excess product.

Suppose $3\nmid C$ and no marked seed receives an odd increment. Then $v_3(n)\le1$ and $|M(a)|=1$. At $a=4m$ with $m$ odd the unique mark must be 17 or 354689. Both are $-1\bmod9$, so their odd full powers supply two threes, a contradiction. This proves the stronger statement that an odd increment at a marked seed is necessary in this class.

For $a=8m$ with $m$ odd and $C$ a square, a unique mark can only be 257. Its odd full exponent forces both three and 43 into the successor product. The primes 43 and 11 are $3\bmod4$, so neither divides $B_a$, a square plus one. When present their exponents are one plus an even increment, hence odd. The component at 43 supplies 11, and the component at 11 supplies another three. This again contradicts $v_3(n)\le1$.

Finally, suppose $C$ has just one prime divisor $r\ge32768$. For even $a\ge10$, the reciprocal estimate at $H=1/r\le2^{-15}$ forces **every** full seed component to be one modulo three. Hence every member of $M(a)$ is raised, so $M(a)=\{r\}$. The first three rows of the table leave only $r=354689$ at $v_2(a)=2$. The separate unrestricted-multiplicity search excludes this possibility at $a\ge60$. At $10\le a<60$, this prime cannot divide $B_a$, since the order of two modulo 354689 is 136. At $1\le a<10$, all default seed components are at most 513 and every subsequent unraised nonseed component is smaller than its supplier, so the first raised prime cannot be so large. At odd $a\ge11$ the previous odd-exponent estimate gives $H>1/60$. Thus **a unitary perfect number with a single raised prime at least 32768 must satisfy $16\mid a$**, irrespective of the multiplicity of that prime. [Reciprocal estimates](squarefree_quotient.md) [Unrestricted-multiplicity search](exterior_gap.md)
