# Two disjoint prime chains with one exceptional odd component

**Classification.** The unitary perfect numbers whose odd prime-power components can be covered by two disjoint chains of simple primes and at most one further component are exactly **6, 60, 90 and 87360**. In each chain the successive primes satisfy $p_{i+1}+1=2^{k_i}p_i$ with arbitrary $k_i\ge1$. The two chain lengths are unrestricted.

If the odd part is squarefree, [Graham's theorem](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) applies. If a chain is empty, the [one-chain result](one_chain.md) applies. Otherwise, in the nonsquarefree case there is one additional component $Q=p^e$ with $e\ge2$ and $Q\ge9$. The published classification for $a=v_2(n)<8$ gives the four numbers in the statement. All four qualify. In particular, $87360$ has the chains $3,5$ and $7,13$, and $90$ has the component $3^2$ and the singleton $5$. [Subbarao, Cook, Newberry and Weber, Theorem 1](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf)

Suppose $a\ge8$. The odd product is at least $T=512/257$. Write $r<s$ for the two roots. If $r\ge7$, then $s\ge11$ and the product is at most $(8/6)(12/10)(10/9)=16/9<T$. For $r=3$ the first chain together with $Q$ has product at most $160/81$, by the one-chain estimate. For $r=5$ it has product at most $(6/4)(10/9)=5/3$. With either bound $C$, one has $s\le(T+C)/(T-C)$, since the second chain has product at most $(s+1)/(s-1)$. These bounds leave 51 pairs of prime roots.

Let $x,y$ be the normalized endpoints of the chains. Their unitary abundancy equation reads

$$
xy = D(1+2^{-a})(1+1/Q),\qquad D=(r+1)(s+1)/2.
$$

At bit position $t$, put $u=\lceil 2^t x\rceil$ and $v=\lceil2^t y\rceil$. Both are even or prime by the [finite endpoint lemma](one_chain.lean). At the next bit the candidates are $2u-1,2u$ and $2v-1,2v$. For a target interval $[L,H]$, discard a rectangle if $uv<4^tL$ or $(u-1)(v-1)>4^tH$. Children with an odd prefix having a proper divisor are impossible. Starting from $(u,v)=(r,s)$ at $t=0$, emptying all rectangles proves no endpoint product belongs to the interval. Using weak bounds at the cell boundaries keeps every genuine possibility.

[The exact search](two_chain_search.py) uses exponent bands $8,9,10,11$ and $a\ge12$. For each root pair and band it chooses a cutoff $B$ and encloses the entire range $Q\ge B$ by $1\le1+1/Q\le1+1/B$. It then checks every smaller proper odd prime power outside the root bases. When necessary it subdivides $a\ge12$ into the single exponents 12 through 22 and the final band $a\ge23$. Every required rectangle is excluded by depth 25. Only proper odd divisors less than 500 are needed to reject prefixes. The calculation discards no otherwise admissible rectangle because of a prime shared between the chains.

The [search](two_chain_search.py) checks 255 large-power bands and 177 smaller powers counted across bands. Ten bands require subdivision. A separate implementation using full trial primality and explicit tests of disjointness gives the same exclusion. The finite endpoint restriction has a Lean proof. The classification also uses the written reduction and the exhaustive computation. Unrestricted numbers of chains and exceptions remain outside this result.


## A reciprocal-sum bound for every unitary perfect number

For every unitary perfect number with $a\ge8$, remove **any two disjoint chains** and let $E$ be the remaining odd prime-power components. The same calculation proves

$$
\prod_{Q\in E}(1+1/Q)>1+1/8193,\qquad
\sum_{Q\in E}1/Q>\log(1+1/8193).
$$

For $a\ge12$, the two bounds hold with 2049 in place of 8193. There is no restriction on the number, values or exponents of the removed or remaining components other than the chain condition on the removed primes.

Indeed, suppose the remaining product $C$ were at most the claimed threshold. In particular $C\le10/9$, so the same argument bounds the two roots. With at most one nonempty chain the full odd product would already be at most $(16/9)(10/9)<512/257$. For two nonempty chains replace $1+1/Q$ in the large-power bands by $C$. Only the real interval $1\le C\le1+1/B$ was used. The largest required $B$ over all root pairs in the five bands was respectively 8193, 4097, 4097, 4097 and 2049. Consequently all pairs are excluded. Taking logarithms proves the reciprocal-sum bound.
