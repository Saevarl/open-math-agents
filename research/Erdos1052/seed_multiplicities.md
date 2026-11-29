# How a large nonseed is supplied when seed multiplicities are controlled

Fix $Y\ge3$ and $H\ge1$. Let $n$ be unitary perfect, $a=v_2(n)$, and $B=2^a+1$. Suppose there is at most one prime $Q>Y$ of $n$ outside $B$. At every prime $s>Y$ dividing $B$ assume

$$
e_s:=v_s(n)\le H v_s(B).
$$

There is no bound on the number of repeated seed primes and no restriction on the exponents at $Q$ or at primes at most $Y$. As $a\to\infty$ in this class:

1. Every prime $r\le Y$ has $e_r=o(a)$, uniformly over these finitely many odd primes.
2. The exceptional prime $Q$ exists and must be supplied by a large seed $s$ with odd exponent $e_s\ge3$ and $Q\nmid s+1$. That seed has $s\ge (1/H-o(1))a$. If in addition $e_s\le H$ at every large seed and $H\ge3$, a supplier satisfies $s\ge2^{(1/(H-1)-o(1))a}$.

In particular these conditions give **finiteness** if every seed above $Y$ has exponent either one or even. Both the number and the bases of these repeated seeds may vary, and even their exponents may be unbounded subject to the displayed multiplicity inequality. The argument below uses the Subspace Theorem and gives no numerical threshold.

## Two height bounds

Every seed contributes at most two binary units. Since $\omega(B)=O(a/\log(a+2))$ and the weights from primes through $Y$ are bounded by $\sum_{2<p\le Y}v_2(p+1)$, unbounded $a$ forces a unique exterior $Q$ of weight $w=v_2(Q^{e_Q}+1)=(1-o(1))a$. In particular $2^w\mid Q+1$, and for large $a$, $Q\equiv7\pmod8$. The one-path return bound rules out $Q\mid s+1$ at every seed, because that would imply $2w\le a+1$. [Weight and path bounds](seed_successor_weight.md)

The component bound gives $\log n=O_{Y,H}(a)$ directly. Set aside the binary component and all seed components with base above $Y$. Their product is at most $D=2^a B^H$, and only $h\le\pi(Y)+1$ other components remain. Apply $n\le(2hD)^{2^h}$, or $n=D$ if there are no remaining components. In particular $e_r=O_{Y,H}(a)$ at every small prime. Moreover $b=e_Q=O_{Y,H}(1)$ automatically since $Q\ge2^w-1$. The same argument bounds $\log n$ by $O_{Y,H,T}(a)$ with any fixed number $T$ of exterior primes, irrespective of their exponents. [Component bound](component_size.lean)

For a fixed odd $r\le Y$, the gcd estimate for multiplicatively independent integer $S$-units gives

$$
\log\gcd(2^a+1,r^e+1)=o(\max(a,e))
$$

as $\max(a,e)\to\infty$ for positive $a,e$. Apply Corvaja and Zannier to $u=-2^a,v=-r^e$, in the fixed finitely generated group of signed units at $2,r$. Distinct prime bases give multiplicative independence for every positive $a,e$. [Corvaja and Zannier, Corollary 1](https://arxiv.org/pdf/math/0311030)

Write $r^e+1=CQ^j$ with the full $Q$-part removed, allowing $j=0$. The part of $C$ at primes through $Y$ is $O_Y(e)$, by lifting the exponent at each fixed prime. The part above $Y$ divides $\gcd(B,r^e+1)^H$, since each large seed $s$ can occur at most $H v_s(B)$ times across the entire divisor-sum identity. Therefore

$$
\log C = o(\max(a,e)).
$$

When $j=0$, this already implies $e=o(a)$ for that row.

## Excluding a small supplier

Suppose along an infinite subsequence that a fixed $r\le Y$ supplies $Q$. Write $e=e_r$ and $j=v_Q(r^e+1)>0$. Then $r^e+1\ge Q\ge2^w-1$, so $e\gg_Y a$. The preceding height bounds give $e=O_{Y,H}(a)$ and $\log C=o(a)$.

Set $c=1-(-1)^j C$ and $L=r^e+c=C(Q^j-(-1)^j)$. We have $2^w\mid L$, $\log |c|=o(a)$, and $\log L\sim e\log r$. Apply Evertse's rational integer corollary to the three coordinates $(r^e,c,-L)$ after division by their gcd $g\le |c|$. They are nonzero with zero sum and have no vanishing proper subsum. At $S=\{2,r\}$ the product of the parts outside $S$ is at most $|c|L/2^w$, even before dividing by $g$. The logarithm of their primitive maximum height is $e\log r+o(a)$. Thus that product is at most the height to the power $1-\epsilon$ for some fixed $\epsilon>0$: the binary saving is $(1-o(1))a\log2$ while $e=O_{Y,H}(a)$. Evertse's corollary bounds the number of such primitive triples, contradicting their unbounded height. No small prime can supply $Q$ for arbitrarily large $a$. The case $j=0$ above now proves assertion 1 for all the small primes. [Evertse, Corollary 1](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf)

The binary row does not supply $Q$ and its own row cannot supply it. Every remaining possible supplier is a seed $s>Y$. An even exponent would make $-1$ a square modulo $Q$, and exponent one is excluded by the path bound. Since $Q\le s^{e_s}+1$ and $e_s\le H v_s(B)$, we get $v_s(B)\log_2 s\ge(1/H-o(1))a$. At such a seed the local lifting inequality gives $s^{v_s(B)}\le(2^{s-1}-1)a$, so $s\ge(1/H-o(1))a$. Under the stronger cap $e_s\le H$, the odd exponent gives $s+1\mid s^{e_s}+1$. Since $Q\nmid s+1$, we have $Q\le(s^{e_s}+1)/(s+1)\le s^{e_s-1}$, yielding the exponential lower bound. If large odd exponents other than one are excluded, $a$ is bounded; then $\omega(n)\le a+2$ and the component bound proves finiteness. [Fixed-cardinality bound](component_size.lean)

## The unused multiplicities at large seeds must grow

Under the hypotheses above, the number of seed rows $s^{e_s}+1$ with $s>Y$ that are divisible by **another seed above $Y$** tends to infinity with $a$. In particular,

$$
\sum_{s>Y,\ s\mid B} \bigl(e_s-v_s(B)\bigr)\longrightarrow\infty.
$$

To see this, set aside all odd components with base at most $Y$ and every large seed component whose successor has all its odd factors at most $Y$. The product of the small components is $\exp(o(a))$ by assertion 1. The product of the additional components is at most the product of their successors. Their odd parts together divide the product of the small prime powers in $n$, and their binary parts together are at most $4^{\omega(B)}=\exp(o(a))$. Thus the entire set-aside product $D$ is $\exp(o(a))$. If only a bounded number of other components remained, the completion inequality $n\le (2hD)^{2^h}$ for $h$ remaining components would contradict $n\ge2^a$. Besides the binary component and $Q$, at most $b=O_{Y,H}(1)$ seed rows can spend a factor of $Q$. All other remaining rows must spend a large seed occurrence. The binary row has already spent $v_s(B)$ occurrences at each seed, proving both conclusions. [Completion inequality](component_size.lean)

Equivalently, for any fixed $Y,F$, **only finitely many unitary perfect numbers** have at most one nonseed above $Y$ and satisfy

$$
\sum_{s>Y,\ s\mid B}(e_s-v_s(B))\le F,
$$

with no bound on $v_Q(n)$. The multiplicity-ratio hypothesis follows automatically with $H=F+1$. This sum counts only large seed occurrences beyond those already present in the binary row. The number of distinct seeds and all small exponents are unrestricted.

With a uniform bound $H$ on the exponents at all primes above $Y$, each large seed can receive at most $H-1$ additional occurrences. Consequently the number of distinct large repeated seeds supplied by another large seed must itself tend to infinity. Thus a fixed bound on their number also gives finiteness, even when their bases can vary.

## When there are two large nonseeds

There is a necessary alternative for any hypothetical infinite family with at most two nonseeds above $Y$ and bounded total excess at the large seeds **and both nonseeds together**, meaning $\sum_{p>Y}(e_p-v_p(B))\le F$. Along such a family there must eventually be exactly two exterior primes. Label them by decreasing binary weight. Then

$$
w_{Q_1}=(1-o(1))a,\qquad w_{Q_2}=o(a),\qquad \log Q_2\gg_{Y,F} a.
$$

The second prime must receive a factor from some row with base at most $Y$ and exponent $\gg_{Y,F}a$ for all sufficiently large members.

Indeed, the set-aside construction in the preceding section now leaves at most $2+F+1$ components: the binary component, the two exterior primes, and at most $F$ seed rows that spend a large odd occurrence after the binary row. Its log product is at most $2\sum_{r\le Y}e_r\log r+O(\omega(B))$, over odd primes. The completion inequality forces some small exponent $e=e_r\gg_{Y,F}a$. Also $e=O_{Y,F}(a)$ by the first component bound. Write $r^e+1=CQ_1^{j_1}Q_2^{j_2}$. The fixed-prime and gcd argument gives $\log C=o(a)$. At least one $j_i$ is positive and each is at most $F$.

If both weights were at least $\delta a$ on a subsequence for fixed $\delta>0$, then $r^e+1-(-1)^{j_1+j_2}C$ would be divisible by $2^{\min w_{Q_i}}$. The same primitive triple and Evertse argument as before gives a contradiction. Thus the smaller weight is $o(a)$ and the binary valuation gives the claim for the larger. If $j_2\log Q_2=o(a)$ along any subsequence, absorb its contribution into $C'=CQ_2^{j_2}$ of log height $o(a)$. Then $j_1>0$ and the one-prime congruence at $Q_1$ gives the same contradiction. Applying this to a row with maximal small exponent proves $j_2>0$ and $\log Q_2\gg_{Y,F}a$ as claimed. The two exterior rows must in turn supply distinct large seed primes. [Proof and resulting finiteness criterion](two_nonseed_suppliers.md)
