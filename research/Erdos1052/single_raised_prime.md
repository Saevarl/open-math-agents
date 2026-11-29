# An absolute bound when the excess product is a prime power

**If a unitary perfect number has excess product $C=r^j$ with $r$ prime and $j\ge1$, then $r\le653$.** The exponent $j$, the binary exponent and the total number of prime factors are unrestricted. For example, the known solutions with nontrivial prime-power excess have $C=3$ and $C=125$. Thus if all raised primes exceed 653 and there is at least one, there must be at least two. [Definition of excess and examples](exterior_gap.md)

## A stronger reciprocal estimate at even binary exponents

Write $H=\sum_{p\mid C}1/p$. For **any** unitary perfect number with even $a=v_2(n)\ge10$, the hypothesis $H\le1/950$ forces every full seed component to be one modulo three. For even $a\ge16$ the same conclusion holds under the weaker hypothesis $H\le1/654$.

Use the path bounds for a seed component two modulo three. In the argument following the component 127, a new supplier $x$ has $127\mid x+1$. If a raised prime also divides its successor, then $x+1\ge2\cdot127\cdot654>32511$. If another surviving child occurs in this path, that child's path descends to a later leaf. Such a leaf is at least $\min(8191,2\cdot654-1)>127$, so again $x+1\ge2\cdot127\cdot128$. All remaining candidates below 32511 are covered by the original dyadic calculation. For the corresponding steps above 7, 13 and 103, a deleted successor factor likewise gives $x+1\ge2p\cdot654$ for predecessor $p$. This exceeds the respective cutoffs 223, 1663 and 823. The smallest non-Mersenne leaf is at least 1307, also above each of the comparison leaves 31 and 127. Thus the same six path bounds remain valid. For $a\ge10$ their upper bounds are all below $2(1-2/949)$, and for $a\ge16$ replacing the binary factor by $65537/65536$ puts them all below $2(1-2/653)$. The omitted paths cost at most $2H/(1-H)$ in inverse product. In each case the stated comparisons contradict unitary perfection. [Six path bounds and admissible successors](squarefree_quotient.md) [Lean rational inequalities](squarefree_quotient.lean)

## Bounding the order of the remaining prime

Assume $r\ge654$. The uniform reciprocal bound gives $r<2^{39}=R$. Odd $a\ge11$ is impossible since then $H>1/60$. For odd $a<11$ the largest full default prime power in $2^a+1$ is at most 43. For even $a<16$ it is at most 257, by factoring the seven binary successors. Starting from two, a first raised prime would have to be reached among these seed factors or through a smaller successor of an unraised component. Thus $a$ is even and at least 16. The sharpened estimate above forces all full seed components to be one modulo three. The set $M(a)$ of primes two modulo three having odd valuation in $2^a+1$ then consists of $r$ alone. The coprime-seed theorem gives $r\nmid a$. The parity alternatives for $v_2(a)=1,2,3$ would give $r=5,41,17,354689$ or $257$. Only 354689 exceeds 653, and it is excluded by the unrestricted-multiplicity search for $a\ge60$. It cannot be a seed at $a<60$ since its order is 136. Consequently $16\mid a$. [Reciprocal bounds](raised_forest.md) [Parity alternatives](seed_parity_layers.md) [Unrestricted reserve search](exterior_gap.md) [Coprime seed](coprime_seed.lean)

Let $h$ be half the multiplicative order of two modulo $r$. Then $h\mid a$ with $a/h$ odd, $2h\mid r-1$, and $2h<R$. Lifting the exponent preserves the odd valuation at $r$ between $2^h+1$ and $2^a+1$, since $r\nmid a$. Monotonicity of $|M|$ under odd multiplication and odd cardinality now give $M(h)=\{r\}$. More generally, for $u\mid h$ with $h/u$ odd, $M(u)$ consists of a single prime $q$. Either $q=r$ or $q\mid h/u$, since a different prime must lose its mark on passing to $h$. In both cases $q<R$. [Lean monotonicity theorem](seed_parity_layers.lean)

Write $t=v_2(a)=v_2(h)$. Its range is $4\le t\le37$. Start at $u=2^t$, so $2^u+1$ is the Fermat number $F_t$. At $t=6,7,8$ a marked prime already exceeds $R$. At $t=9,11,12$ there are at least two marks. The integers used to check these facts are in the table. For the last three rows each displayed factor is two modulo three, is coprime to its complementary divisor of $F_t$, and is coprime to the other displayed factor. Each therefore contains a different prime of odd valuation congruent to two modulo three. For the first three rows the checker proves primality and verifies exact valuation one. The factors are from published Fermat factorizations. [Brent, Table 1 and §1](https://maths-people.anu.edu.au/brent/pd/rpb161.pdf) [Keller's factor table](https://homes.cerias.purdue.edu/~ssw/keller.html)

| $t$ | Witnesses |
|---:|---|
| 6 | 67280421310721 |
| 7 | 59649589127497217 |
| 8 | 1238926361552897 |
| 9 | 2424833 and 7455602825647884208337395736200454918783366342657 |
| 11 | 974849 and 3560841906445833920513 |
| 12 | 114689 and 26017793 |

At $t=4,5,10$ the respective initial marks are $q=65537,641,45592577$. If this mark is $r$, retain it when $r\ge654$. Otherwise $u'=2^t q$ divides $h$. At $u'$ the valuation of $q$ has increased by one, while all other old seed valuations are unchanged. The unique new mark must therefore be at a prime $p$ absent from $F_t$. Its order is $2u'$, because $u'$ has just one odd prime factor to the first power. Thus $p=2u'k+1<R$, $p\equiv2\bmod3$ and $2^{u'}\equiv-1\bmod p$. Exhausting these progressions gives no possible $p$ in any of the three cases.

For $13\le t\le37$, the order of two at every prime dividing $F_t$ is $2^{t+1}$. The same direct scan through the candidates below $R$ finds only the pairs $(18,13631489)$, $(19,70525124609)$ and $(23,167772161)$. Each satisfies $2^{t+1}q\ge R$. Such a mark cannot disappear on the way to $h$, since that would require $2^{t+1}q\mid2h<R$. Each is therefore a candidate for $r$ itself. The scan uses exact modular arithmetic, with no need to factor any of these large Fermat numbers. [Order and witness checker](single_raised_prime.py)

## The five unbounded-multiplicity cases

For a sorted prefix of the full odd prime powers, let $N/D=\prod x/(x+1)$ and let $F$ be its available simple targets. Take $D$ to be the actual product of the successors without cancellation. Its binary valuation is already used in the successor product $2^{a+1}Q$ with $Q$ odd. Therefore $a\ge v_2(D)-1$. Since $a\ge16$, every prefix has the valid lower bound
$$
 T=2^{\min(512,\max(16,v_2(D)-1))}\le2^a .
$$
The adaptive lower bound matters when a long prefix approaches inverse abundancy $1/2$. The omitted components must still reach $(1+2^{-a})/2$.

There is only one raised base $r$. The leaf successors after removing edges into $r$ take the form $2^i r^j$ with $i\ge1$ and $j\ge0$. Suppose all remaining components are at least $b$. For each $r^j\le b$ its dyadic leaf sum costs at most $4/b$, and all $r^j>b$ together cost at most $3/b$. At most $|F|$ paths cross from the prefix, at a further cost of $2|F|/b$. In each state verify $2TN>(T+1)D$ and take
$$
 b=1+\left\lfloor\frac{2TN(2|F|+27)}{2TN-(T+1)D}\right\rfloor .
$$
The search verifies $b<r^6$ everywhere, so at most six values of $j$ qualify for the $4/b$ term. The combined cost is at most $(2|F|+27)/b$, strictly too small to reach the required inverse product. The prefix itself also exceeds that product. Thus another component exists below $b$. Enumerate every candidate with $x+1=2^i r^j d$ where $d$ is a subset product from $F$. Omit $x=r$ since $r$ is raised, check coprimality with the prefix, and retain all possible prime powers. This argument applies for every $v_r(C)\ge1$. [Leaf bound and prefix enumeration](exterior_gap.md)

| $t$ | Possible $r$ | Prefixes visited in Python | Largest cutoff |
|---:|---:|---:|---:|
| 4 | 65537 | 13379 | 403686015659391150522998 |
| 10 | 45592577 | 1731 | 1364095263097 |
| 18 | 13631489 | 1623 | 3454813521066 |
| 19 | 70525124609 | 1506 | 1364095263097 |
| 23 | 167772161 | 1506 | 1364095263097 |

Each exhaustive tree finishes. This rules out every possible $r\ge654$.

From the repository root, run with Python assertions enabled and GNU factor available.

~~~sh
python3 research/Erdos1052/single_raised_prime.py
~~~

The full finiteness problem still includes arbitrary exponents at smaller raised primes and excess products with arbitrarily many distinct prime factors.
