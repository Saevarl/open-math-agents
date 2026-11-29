# Bounded valuations of the binary exponent for bounded residual support

Let $n=2^a m$ be unitary perfect, $m$ odd, and $Q=m/(2^a+1)$. **For each fixed $K$ and each fixed prime $\ell$ there is a bound on $v_\ell(a)$ over all examples with $\omega(Q)\le K$.** The number of other primes dividing $a$ is unrestricted.

The argument also constrains the primes that can persist in the exponents of an infinite sequence. Take any sequence of distinct examples with $\omega(Q)\le K$. Pass to a subsequence on which the valuations of $a$ at each fixed prime are eventually constant or tend to infinity and the sorted primes of $Q$ are fixed or tend to infinity. Let $A$ be the primes eventually dividing $a$, let $R$ be the fixed bases in $Q$, and put $S=\{2\}\cup R$. Then $A$ is infinite by the small-prime restriction, but
$$
 \#\{\ell\in A:\ell\le X\}=O((1+\log X)^{|R|+1}).
$$
The constant can depend on the subsequence. In particular $\sum_{\ell\in A}\ell^{-\varepsilon}$ converges for every $\varepsilon>0$. [Small-prime restriction](residual_exponent_factors.md)

## Fixed primes with unbounded components

Suppose there are $t$ distinct fixed primes $s_1,\dots,s_t$ outside $S$ whose exponents $e_i=v_{s_i}(n)$ all tend to infinity. Each integer $s_i^{e_i}+1$ is supported on $S$ and the same $k\le K-|R|$ moving primes dividing $Q$. We show $t\le k$. The argument works for any fixed distinct primes outside $S$ with this successor property.

Let $L=\max_i e_i$. All row exponents at their successor primes are $O(L)$, with constants depending on the fixed bases. Pass to a subsequence where each $\log e_i/\log L$ has a limit. Call the indices with positive limit $I$. They include a maximizing index. For each moving prime $q$ used in at least one of the rows (pass to a subsequence to fix the incidence pattern), also take a limit of $\log\log q/\log L$. It lies in $[0,1]$. Let $T$ be those with positive limit. A prime in $T$ cannot divide a row outside $I$, by comparing $\log q$ with $\log(s_i^{e_i}+1)$.

If $|I|>|T|$, the integer matrix of row valuations at $T$ has a nonzero integral relation among its rows, with coefficients $c_i$ of magnitude $O((1+L)^{|T|})$. Indeed choose a maximal independent collection of rows and a nonzero square minor on their columns; adjoining any dependent row gives a relation by the corresponding minors. In rank zero use a single coefficient one.

Consider the real linear form
$$
 \Lambda=\sum_{i\in I}c_i\bigl(\log(s_i^{e_i}+1)-e_i\log s_i\bigr).
$$
Expand the first logarithms in prime factors. All primes in $T$ cancel. The remaining bases are fixed primes in $S$, the fixed $s_i$, and at most $k$ moving primes with $\log q=L^{o(1)}$. None of the moving primes equals any $s_i$ for sufficiently late sequence members. At least one $s_i$ has nonzero coefficient $-c_i e_i$, so unique factorization makes $\Lambda\ne0$. The coefficients have polynomial size in $L$. Matveev's theorem gives $-\log|\Lambda|\le L^{o(1)}$: the number of bases is fixed, the product of their logarithmic heights is $L^{o(1)}$, and the logarithm of the coefficient bound is $O(\log L)$. But each summand before multiplying by $c_i$ is $\log(1+s_i^{-e_i})$, and every $e_i$ in $I$ exceeds $L^\gamma$ for some common fixed $\gamma>0$ for all sufficiently late members. Thus $|\Lambda|\le \exp(-cL^\gamma)$, a contradiction. [Matveev's logarithm estimate](https://www.mathnet.ru/eng/im314)

It follows that $|I|\le|T|$. Remove the rows in $I$ and the primes in $T$. The remaining rows still tend to infinity and use none of the removed primes. Induction on the number of rows gives $t-|I|\le k-|T|$, proving $t\le k$. In particular only finitely many fixed primes outside $S$ can have a component tending to infinity on this subsequence.

## Fixed prime powers with smooth successor

For fixed finite $S$, only finitely many prime bases $s$ have $s^e+1$ supported on $S$ for some $e\ge2$. Take a prime $t\mid e$. If $t$ is odd, put $x=s^{e/t}$. The integer $(x^t+1)/(x+1)>1$ has a prime divisor $q\in S$. Either $q=t$, or the order of $x$ modulo $q$ equals $2t$, by the alternating-sum calculation. The quotient is odd for odd $s,t$. The argument concerns odd seed bases; including $s=2$ adds at most one base. Thus $t\le\max S$. When $t=2$ this bound holds as $2\in S$. [Alternating-sum identities](residual_exponent_factors.lean)

For each of the finitely many $t$, the polynomial $x^t+1$ has two distinct roots $\alpha,\beta$ in its splitting field. If its value is supported on $S$, the algebraic integers $x-\alpha$ and $x-\beta$ are units away from the places above $S$, because their product with the other integral factors equals that value. Enlarge the finite set of places by the primes dividing $\beta-\alpha$. Then $(x-\alpha)/(\beta-\alpha)$ and $-(x-\beta)/(\beta-\alpha)$ are units outside that set and sum to one. The $S$-unit equation gives finitely many possibilities for $x$, proving the assertion. [Beukers and Schlickewei, *The equation x + y = 1 in finitely generated groups*](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/78/2/109078/the-equation-x-y-1-in-finitely-generated-groups)

Take a further diagonal subsequence to stabilize the exponents of $n$ at every fixed prime, allowing divergence to infinity. A fixed seed is a prime dividing $2^a+1$ eventually along this subsequence. If its exponent in $n$ is eventually a constant $e\ge2$, its successor is a fixed integer supported on $S$ because the moving primes eventually exceed it. Together with the preceding rank bound this gives a **finite exceptional set** $F$ containing $S$ such that every fixed seed $s\notin F$ eventually occurs in $n$ to exponent exactly one. In particular its successor $s+1$ is supported on $S$.

## Bounding each fixed valuation

If $v_\ell(a)$ were unbounded under $\omega(Q)\le K$, choose a sequence along which it tends to infinity. The bounded-seed argument already bounds $v_2(a)$, so $\ell$ is odd. Pass to a subsequence fixing $u=2^{v_2(a)}$ and use $S,F$ as above. For fixed $h$ consider the layer
$$
 V_h=(2^{u\ell^h}+1)/(2^{u\ell^{h-1}}+1).
$$
All its prime divisors other than $\ell$ have order $2u\ell^h$ modulo the prime for the base 2. They are fixed seeds since $u\ell^h$ eventually divides $a$ with odd quotient. For sufficiently large $h$ they exceed every element of $F$. Thus each has exponent one in $V_h$ and has successor supported on the same fixed $S$. This supplies all the hypotheses of the two-logarithm contradiction: Yu's estimate applied to $(s+1)/2\equiv1\bmod\ell^h$ forces $\log s\gg (u\ell^h)^\eta$, while replacing the $s$ in the product for $V_h$ by $s+1$ gives a nontrivial fixed-prime logarithm closer to zero than Matveev permits. The earlier argument spells out both inequalities. This proves the claimed valuation bound. [Cyclotomic contradiction](residual_exponent_factors.md)

## Counting the primes that persist

For a sufficiently large prime $\ell\in A$, use the single layer $V=(2^{u\ell}+1)/(2^u+1)$. Since $\ell>2^u+1$, the prime $\ell$ does not divide $V$. Every prime $s\mid V$ has order $2u\ell$ and exceeds every element of $F$ once $\ell$ is large. Therefore $V$ is squarefree and each $s+1$ is supported on $S$. Put $W=(2^u+1)\prod_{s\mid V}(s+1)$. Its prime factors lie in a fixed finite set. Moreover
$$
 \log(W/2^{u\ell})=\log(1+2^{-u\ell})+\sum_{s\mid V}\log(1+1/s)>0 .
$$
The coefficients of this fixed-base linear form are $O(\ell)$. Its value is at least $\ell^{-C}$ for some $C$ depending on $S,u$. There are $O(\ell)$ terms in the sum, so some $s\le\ell^{C+2}$ for every sufficiently large $\ell$. Also $\ell\mid s-1$.

For $\ell\le X$ such a successor $s+1$ is at most $1+X^{C+2}$. Its binary part is 2 or 4, and all its odd primes are in $R$. There are $O((1+\log X)^{|R|})$ possible successors, by counting exponent vectors. Each $s-1$ has at most $O(1+\log X)$ distinct prime divisors, giving the claimed count. The convergence follows by dyadic summation. These arguments still permit an infinite, sparse set of distinct primes in the binary exponent. They give no bound for unrestricted $Q$.

## Finiteness with seven distinct residual prime bases

The same smooth-successor lemma extends the six-prime classification to **finiteness for $\omega(Q)\le7$**, without an a priori bound on $a$. Suppose an infinite sequence had this property. It has $a\to\infty$ after passing to a subsequence. After removing the five least bases the remaining reciprocal sum exceeds $2^{-30}$. Thus at least six bases are present, and the sixth smallest is less than $2^{31}$, since at most two primes remain. After a subsequence, at most one prime base of $Q$ can tend to infinity. [Five-prime deletion estimate](six_residual_bases.md)

The odd-row product theorem forces at least one growing prime base $q$ with its multiplicity in $Q$ tending to infinity. To see the specialization directly, choose a cutoff exceeding the six fixed bases and delete one occurrence of any prime above it. On an infinite sequence, the product remaining above the cutoff is at least a fixed positive power of $n$. If the single remaining prime had bounded exponent in $Q$, delete that fixed number of occurrences instead to obtain a contradiction. [Product bound after deleting a fixed number of occurrences](odd_row_mass.md)

Now the row $q^{v_q(n)}+1$ has all its odd prime factors in $Q$ and is coprime to $q$. It is therefore supported on the *fixed* set consisting of 2 and the other bases. Its exponent $v_q(n)\ge v_q(Q)$ eventually exceeds one. The smooth-successor lemma gives only finitely many possible $q$, a contradiction. The same proof gives finiteness whenever all but one residual prime lie in any prescribed finite set. For seven bases the complete enumeration through $a=195$ yields only the four values from the six-base classification; the present argument does not enumerate the remaining finite possibilities. [Bounded enumeration](six_residual_bases.md)
