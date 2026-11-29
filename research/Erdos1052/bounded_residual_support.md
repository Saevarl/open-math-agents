# Finiteness with a bounded number of primes in the residual factor

Let $n=2^a m$ be a positive even unitary perfect number, with $m$ odd, and set $B=2^a+1$, $Q=m/B$. The unitary divisor identity gives $B\mid m$ and
$$
\prod_{v\mid m,\ v\ {\rm prime}}(v^{e_v}+1)=2^{a+1}Q,\qquad e_v=v_v(n).
$$
Write $K=\omega(Q)$, with $\omega(1)=0$.

**Theorem.** For every fixed $K_0$ there is an effectively computable upper bound on all unitary perfect numbers satisfying $K\le K_0$. In particular finiteness in Erdős #1052 is equivalent to the existence of an absolute upper bound on $\omega(Q)$. More quantitatively, for the natural iterated logarithm counted until the argument is at most one,
$$
 \log^* n\le K+\log^*(K+2)+O(1)
$$
with an absolute effective additive constant.

The number of prime factors of $B$ can vary freely, as can $a$ and its factorization. The conclusion also applies with a bound just on the sum of the numbers of nonseed primes and repeated seed primes, since every prime in $Q$ belongs to one of these two sets. The theorem gives neither an absolute bound on $K$ nor a classification for a given $K$. For odd $n>1$ each row is even, so there can be at most one prime row in $2n$, and $p^e+1=2p^e$ is impossible. The integer 1 also fails the unitary divisor identity.

## Bounding every exponent reachable from one residual prime

Fix $p\mid Q$. From each prime $v$ reached from $p$, include every odd prime factor of $v^{e_v}+1$. Let $T$ be the resulting set including $p$, let $k=|T|\le K$, $P=\prod_{v\in T}e_v$, and $E=\max_{v\in T} e_v$. Sort the prime powers in $T$ as $x_1<\cdots<x_k$. The positive integer row weights give
$$
 2^W=p^d\prod_{i=1}^k(1+1/x_i)^{w_i},\qquad
 1\le d,w_i\le P,\qquad W\log 2\le 2P\log p .
$$
In brief, write $M=\operatorname{diag}(e_v)-(v_t(v^{e_v}+1))_{v,t\in T}$. The odd part of each row is smaller than $v^{e_v}$. Testing on the vector $(\log v)_v$ gives a convergent Neumann series for the inverse after diagonal normalization. Its row at $p$ is positive everywhere by reachability. Column valuation budgets bound the determinant and all cofactors by $P$. Multiplying the rows with weights from row $p$ of the adjugate gives the identity. Also $\sum_i\log(1+1/x_i)<\log 2$ by unitary perfection, giving the bound on $W$. [Full determinant and minor argument](residual_row_matrix.md)

For each $0\le j<k$, define
$$
 L_j=W\log2-d\log p-\sum_{i\le j}w_i\log((x_i+1)/x_i).
$$
The exact identity gives
$$
 0<L_j=\sum_{i>j}w_i\log(1+1/x_i)\le kP/x_{j+1}.
$$
Every term still to be removed has positive weight. Thus the rational number $\exp L_j-1$ is nonzero at every step, even if some of its bases are multiplicatively dependent.

Apply the real, degree-one form of Matveev's theorem to $\exp L_j-1$, with $t=j+2$ positive rational bases. Admissible heights are $\log 2,\log p,\log(x_i+1)$ for $i\le j$, since each ratio is in lowest terms. The maximum absolute coefficient is at most $H=3P\log p$. The lower bound is
$$
 \log|\exp L_j-1|>
 -1.4\,30^{t+3}t^{4.5}(1+\log H)(\log2)(\log p)
 \prod_{i\le j}\log(x_i+1).
$$
If $L_j\le1$, then $\exp L_j-1\le2L_j$. If $L_j>1$, then $x_{j+1}<kP$ already. Since $\log P\le k\log E$ and each $\log(x_i+1)>1$, both cases give
$$
 \log(x_{j+1}+1)\le G(1+\log E)\prod_{i\le j}\log(x_i+1),\qquad
 G=\exp(c(k+2)^2)(1+\log p)^2
$$
with an effective absolute $c$, enlarged to absorb $\log(2kP)$ and the constants above. The preceding displayed Matveev bound makes this choice independent of $p$ and the other primes. [Bugeaud, Mignotte and Siksek, Theorem 9.4](https://samirsiksek.github.io/siksek.github.io/papers/fibannalsfinal.pdf)

Putting $A=G(1+\log E)$, induction gives $\log(x_j+1)\le A^{2^{j-1}}$ for $1\le j\le k$. The largest component has logarithm at least $E\log3$, even if the largest exponent belongs to a different component. With $M_0=2^{k-1}$ and $y=\log E$, we obtain
$$
 y\le M_0(\log G+\log(1+y)),\qquad
 y\le 2M_0\log G+4M_0^2.
$$
The second inequality uses $\log(1+y)\le2\sqrt y$ and $2M_0\sqrt y\le y/2+2M_0^2$. In particular, after replacing $k$ by $K\ge1$, there is an integer bound $F(K,p)\ge E$ satisfying
$$
 F(K,p)\le A_K(1+\log p)^{b_K},\qquad
 b_K=4\cdot 2^{K-1},\qquad \log A_K=O(4^K+2^K(K+2)^2).
$$
One can take an integer majorant for the preceding exponential and enlarge $A_K$ by an absolute factor to cover rounding. All constants here are effective. In particular $v_p(Q)\le e_p\le F(K,p)$, independently of the sizes or valuations of the other roots. [Lean logarithm inequality](bounded_residual_support.lean)

## Forcing another prime before the capacities run out

Use $C=4^{K+1}$ and $D_j=2^{(2K+4)(3^j-1)}$. When $2^a\ge2D_j$, at least $j$ odd components exist and the product of their first $j$ successors, ordered by size, is at most $D_j$. To recall the argument, all successors are distinct and supported on the primes of $2Q$. Their reciprocals from $Y$ on sum to at most $C/\sqrt Y$, by the Euler product at $1/2$ over this finite support. The partial inverse abundancy after $i$ rows exceeds $1/2$ by at least $1/(2D_i)$ if its denominator is at most $D_i$. The full inverse abundancy is $(1+2^{-a})/2$. For $i<j$ the tail therefore costs at least $1/(4D_i)$, which bounds the next successor by $16C^2D_i^2$. Induction gives the assertion since $D_{i+1}=16C^2D_i^3$. [Prefix inequality](residual_exponent_factors.md)

Suppose we already know a set $R$ of distinct primes in $Q$. Put
$$
 c_R=\sum_{p\in R}F(K,p),\qquad j=K+c_R+2 .
$$
Either $2^a<2D_j$, giving an upper bound on $a$, or the prefix assertion applies. At most $K$ of its rows have bases outside $B$, as every nonseed base divides $Q$. A seed prime $s\mid B$ cannot be $7\bmod8$. In that residue class 2 is a square and $-1$ is a nonsquare modulo $s$, contrary to $2^a\equiv-1\pmod s$. Thus $s^{e_s}+1$ has 2-adic valuation at most 2, and a seed successor which is a pure power of two must be exactly 4. Only one row can have that successor. Consequently at least $c_R+1$ seed rows in the prefix have an odd prime factor. The product of *all* odd rows contains only $\sum_{p\in R}v_p(Q)\le c_R$ occurrences from $R$. At least one prefix row therefore contains a prime $p'\mid Q$ outside $R$, and $p'\le D_j$. [Seed congruence](seed_primes.lean) [Lean valuation-capacity inequality](bounded_residual_support.lean)

Start with $R=\varnothing$. At each node either $a$ is bounded or a distinct new prime is forced from a specified finite interval. The latter alternative is impossible at depth $K$. Taking the maximum of the stopping bounds over this finite tree bounds $a$ effectively, including $K=0$. The binary valuation of the row product bounds the number of odd components by $a+1$. With $h\le a+2$ total components, the completion inequality with empty prefix gives $n\le (2h)^{2^h}$. This proves finiteness. [Lean finite-branching argument](bounded_residual_support.lean) [Lean completion bound](component_size.lean)

## Counting the iterated logarithms

Take $K\ge1$, allowing absolute constants below to increase. If all roots at a node satisfy $1+\log p\le X$, where $X\ge2$, its prefix length satisfies $j\le K+2+K A_K X^{b_K}$. From the formula for $D_j$ there exists an effective $H_K\ge2$ with $\log H_K=O(4^K+2^K(K+2)^2)$ such that both the new root and the stopping alternative obey
$$
 1+\log p'\le \exp(H_K X^{b_K}),\qquad
 a+2\le\exp(H_K X^{b_K}),
$$
respectively. For the second bound use $a<1+\log_2 D_j$ in the stopping alternative.

Set $\theta=1/(2b_K)$ and put $U_0=\max(2^{1/\theta},(2H_K/\theta)^2,e^2)$. Set $U_{i+1}=\exp U_i$. If $X=U_i^\theta$, then $H_K X^{b_K}=H_K\sqrt{U_i}\le\theta U_i$. Thus through depth $i$ every discovered root has $1+\log p\le U_i^\theta$, and one further step bounds $1+\log p'$ or $a+2$ by $U_{i+1}^\theta$ in the corresponding inequality. At most $K$ roots are added, so $a+2\le U_{K+1}$. The explicit choices give $U_0\le\exp(\exp(c'(K+2)))$ with absolute effective $c'$, and hence $\log^*U_0\le\log^*(K+2)+O(1)$. The completion inequality adds at most an absolute number of further logarithms. This proves the quantitative assertion. The case $K=0$ is absorbed by the constant.

The analytic input is a published theorem on linear forms in logarithms. The companion Lean file checks the real inequality used to bound the exponents, the valuation count, and the finite-branching argument from its stated arithmetic hypotheses. The number-theoretic proof above is a written proof. For comparison, Subbarao and Warren treat a bound on the full number of prime divisors or on the binary exponent, and Maciejewski treats a bounded enumeration of source components. [Subbarao and Warren](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf) [Maciejewski](https://arxiv.org/abs/2605.20475)
