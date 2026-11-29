# How a large nonseed is supplied when seed multiplicities are controlled

Fix $Y\ge3$ and $H\ge1$. Let $n$ be unitary perfect, $a=v_2(n)$, and $B=2^a+1$. Suppose there is at most one prime $Q>Y$ of $n$ outside $B$, with $v_Q(n)\le H$ if present. At every prime $s>Y$ dividing $B$ assume

$$
e_s:=v_s(n)\le H v_s(B).
$$

There is no bound on the number of repeated seed primes and no restriction on exponents at primes at most $Y$. As $a\to\infty$ in this class:

1. Every prime $r\le Y$ has $e_r=o(a)$, uniformly over these finitely many odd primes.
2. The exceptional prime $Q$ exists and must be supplied by a large seed $s$ with odd exponent $e_s\ge3$ and $Q\nmid s+1$. That seed has $s\ge (1/H-o(1))a$. If in addition $e_s\le H$ at every large seed and $H\ge3$, a supplier satisfies $s\ge2^{(1/(H-1)-o(1))a}$.

In particular these conditions give **finiteness** if every seed above $Y$ has exponent either one or even. Both the number and the bases of these repeated seeds may vary, and even their exponents may be unbounded subject to the displayed multiplicity inequality. The argument below uses the Subspace Theorem and gives no numerical threshold.

## Two height bounds

Every seed contributes at most two binary units. Since $\omega(B)=O(a/\log(a+2))$ and the weights from primes through $Y$ are bounded by $\sum_{2<p\le Y}v_2(p+1)$, unbounded $a$ forces a unique exterior $Q$ of weight $w=v_2(Q^{e_Q}+1)=(1-o(1))a$. In particular $2^w\mid Q+1$, and for large $a$, $Q\equiv7\pmod8$. The one-path return bound rules out $Q\mid s+1$ at every seed, because that would imply $2w\le a+1$. [Weight and path bounds](seed_successor_weight.md)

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

Suppose along an infinite subsequence that a fixed $r\le Y$ supplies $Q$. Write $e=e_r$, $b=e_Q\le H$, and $1\le j\le H$. Then $r^e+1\ge Q\ge2^w-1$, so $e\gg_Y a$ and $\log C=o(e)$.

Let $E$ be the greatest exponent at an odd prime through $Y$. At any such receiving prime $t$ the binary row contributes a prime power at most $B$. The contribution from *all* large seed rows has logarithm $O_{Y,H}(a)$: the product of the factors $t^{v_t(s^{t-1}-1)}$ is at most $B^{t-1}$, and $\sum_{s>Y,\,s\mid B}\log e_s\le\sum_s e_s\le H\sum_s v_s(B)=O_H(a)$. The other small rows contribute $O_Y(1+\log E)$ to the logarithm, again by lifting the exponent. Finally $Q^b+1$ contributes at most $O_{Y,H}(e)$ since $Q\le r^e+1$. Taking the largest small exponent gives $E=O_{Y,H}(a+e+\log E)$ and hence $E=O_{Y,H}(a+e)$.

At the particular receiving prime $r$, put $l=v_r(Q^b+1)$. From $CQ^j\equiv1\pmod{r^e}$ and $Q^b\equiv-1\pmod{r^l}$ we get

$$
r^{\min(e,l)}\mid C^b-(-1)^j.
$$

The integer on the right is nonzero since $C$ is even and at least two. Thus $\min(e,l)=o(e)$ and in particular $l=o(e)$. The incoming valuation at $r$ now gives $e=O_{Y,H}(a+\log E)+o(e)$, proving $e=O_{Y,H}(a)$.

Set $c=1-(-1)^j C$ and $L=r^e+c=C(Q^j-(-1)^j)$. We have $2^w\mid L$, $\log |c|=o(a)$, and $\log L\sim e\log r$. Apply Evertse's rational integer corollary to the three coordinates $(r^e,c,-L)$ after division by their gcd $g\le |c|$. They are nonzero with zero sum and have no vanishing proper subsum. At $S=\{2,r\}$ the product of the parts outside $S$ is at most $|c|L/2^w$, even before dividing by $g$. The logarithm of their primitive maximum height is $e\log r+o(a)$. Thus that product is at most the height to the power $1-\epsilon$ for some fixed $\epsilon>0$: the binary saving is $(1-o(1))a\log2$ while $e=O_{Y,H}(a)$. Evertse's corollary bounds the number of such primitive triples, contradicting their unbounded height. No small prime can supply $Q$ for arbitrarily large $a$. The case $j=0$ above now proves assertion 1 for all the small primes. [Evertse, Corollary 1](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf)

The binary row does not supply $Q$ and its own row cannot supply it. Every remaining possible supplier is a seed $s>Y$. An even exponent would make $-1$ a square modulo $Q$, and exponent one is excluded by the path bound. Since $Q\le s^{e_s}+1$ and $e_s\le H v_s(B)$, we get $v_s(B)\log_2 s\ge(1/H-o(1))a$. At such a seed the local lifting inequality gives $s^{v_s(B)}\le(2^{s-1}-1)a$, so $s\ge(1/H-o(1))a$. Under the stronger cap $e_s\le H$, the odd exponent gives $s+1\mid s^{e_s}+1$. Since $Q\nmid s+1$, we have $Q\le(s^{e_s}+1)/(s+1)\le s^{e_s-1}$, yielding the exponential lower bound. If large odd exponents other than one are excluded, $a$ is bounded; then $\omega(n)\le a+2$ and the component bound proves finiteness. [Fixed-cardinality bound](component_size.lean)
