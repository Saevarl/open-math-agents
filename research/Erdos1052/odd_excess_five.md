# The excess product cannot be five at an odd binary exponent

Let $n=2^a BQ$ be unitary perfect, with $B=2^a+1$ and $BQ$ odd. For each odd prime $p$ let $e_p=v_p(n)$, and define
$$
 C=\prod_{p\mid BQ}p^{\max(0,e_p-\max(1,v_p(B)))}.
$$
**If $a$ is odd, then $C\ne5$.** All other prime powers, including repeated prime powers occurring at exactly their seed valuations, are allowed. The argument below proves the classification. Lean independently generates the small rows and checks the finite exclusions in its kernel. [Lean finite enumeration](odd_excess_five.lean) [Python arithmetic certificate](odd_excess_five.py) [Exponent and forest definitions](squarefree_quotient.md)

Suppose $C=5$. Since $a$ is odd, $5\nmid B$ and the full component at 5 is 25. Every other odd base has its default exponent. Thus $v_5(Q)=2$, no seed prime divides $Q$, and every prime of $Q$ other than 5 occurs simply. The successors of 25 and 13 force the components 13 and 7. The prime 3 divides $B$, so $3\nmid Q$ and none of the odd successors is divisible by 3.

The exact excess-product search at $1\le a\le195$ and $C\le5$ visits 1165 states. It gives only $6,60,90,87360$, all with $C=1$ or $3$. It remains to consider $a\ge196$. [Bounded-exponent checker](excess_product.py)

## Forcing three small components

Take $X=6400$. Consider each odd prime power $x=p^e\le X$ in increasing order. At base 5 the only candidate is 25. A proper power at any other base can occur only at a seed. Since $a$ is odd, the power of two dividing the order of 2 modulo that base must then be exactly two. Factor the odd part of $x+1$. Reject the row if that odd part contains 3, more than two factors 5, or any other repeated prime. This produces 392 candidate rows.

Branch on including the row, subject to the following conditions. Include 7, 13 and 25. Use each base at most once. Each odd successor factor other than 5 must be a previously included simple component which has not already supplied such a factor. This follows from the exact valuations in $Q$ and $q\le(x+1)/2<x$ for an odd $q\mid x+1$. Charge occurrences of 5 to its total budget of two. Keep the partial product of the inverse abundancy factors strictly above $1/2$, since the full odd product is $P=(1+2^{-a})/2$.

At the end of a branch put $V=\prod x/(x+1)$ over included components. Let $b$ count included simple primes other than 3 not yet used as odd successor factors. This allows even a simple seed with no supplier, which only increases $b$. Let $f$ count occurrences of 5 already used. Remove edges targeting 5 and use the forest from the preceding proof. A path continuing from the short rows to its first omitted vertex can use one of the $b$ available vertices. Each newly started non-Mersenne path uses a further occurrence of 5, so there are at most $2-f$ of those. Each loses at most $2/(X+1)$ in inverse abundancy above the cutoff. Newly started Mersenne paths have exponent index at least 13, and their total loss is at most $\sum_{j\ge13}2/2^j=4/8192$. Consequently a true solution must satisfy
$$
 V\left(1-\frac{2(b+2-f)}{X+1}-\frac4{8192}\right)
 \le P\le\frac{1+2^{-196}}2.
$$
All products and inequalities in the program are checked with integers. There are 5697 completed subsets before the last inequality and three after it. All three contain the **simple components 3, 19 and 79**. An independent enumeration that factors each odd integer by trial division and first discards unreachable rows gives 108 reachable candidates, the same 5697 completed subsets and the same three survivors. The Lean checker separately regenerates the 108 reachable rows by trial division with all primes through 79. For each of 3, 19 and 79 it forbids that row and proves that every resulting branch violates an inclusion constraint or an inverse-product bound. It also applies the same tail inequality at intermediate cutoffs. Its axiom audit reports only propositional extensionality. The intersection of the three sets of component values is $\{3,7,13,19,25,31,37,61,79,157\}$.

## The missing occurrence of 5

The simple component 3 gives $v_3(B)=1$. Thus $3\nmid a$: if $3\mid a$, then $a/3$ is odd and $9\mid2^a+1$. The order of 2 modulo 19 is 18, so 19 cannot be a seed. Also $2^{39}\equiv1\pmod{79}$, so the order modulo 79 is odd and 79 cannot be a seed. Their two successors $20$ and $80$ each consume one occurrence of 5 in $Q$.

Since $a\ge196$, the odd integer $B/3$ is $3\bmod4$. It is the product of all seed components except 3. At least one such component $x=s^{e_s}$ is $3\bmod4$. Its exponent is odd. A seed base cannot be $7\bmod8$, since 2 is a quadratic residue and $-1$ a nonresidue at every such prime. Hence $s$ and $x$ are $3\bmod8$. No odd successor is divisible by 3, so $x\equiv1\pmod3$. Together these facts give $x\equiv19\pmod{24}$. The odd integer $(x+1)/4$ is $2\bmod3$ and has a prime factor $q\equiv2\pmod3$.

Every such factor of an odd successor divides $Q$. If $q\ne5$, then $q$ is a simple component and its own successor $q+1$ is divisible by 3, impossible. Thus $5\mid x+1$. This is a third occurrence, since $x$ is a seed component and neither 19 nor 79 is a seed. It contradicts $v_5(Q)=2$ and proves the theorem.
