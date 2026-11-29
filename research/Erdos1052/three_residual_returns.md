# Three unrestricted residual primes with two bounded exponents

Write a unitary perfect number as $n=2^a m$ with $m$ odd and $Q=m/(2^a+1)$. Fix a finite set of primes $R_0$ and an integer $F$. **Only finitely many such $n$ have at most three prime divisors of $Q$ outside $R_0$ and at most one of those primes with exponent in $n$ greater than $F$.** Thus in an infinite sequence with three growing residual primes, at least two of their full component exponents must become arbitrarily large together. The proof addresses both parities of the exceptional exponent.

For example, for $\omega(Q)\le9$ the five-prime deletion bound puts the sixth least residual prime below $4\cdot2^{30}$ for $a\ge23$. It suffices in the theorem to take $R_0$ to contain the primes below this number. A family in that class with at most one prime above the cutoff occurring to exponent greater than $F$ is finite. [Deletion bound](six_residual_bases.md)

## Sizes and the return to the exceptional prime

Suppose there is an infinite sequence. Pass to a subsequence where $a\to\infty$ and each of the at most three ordered primes outside $R_0$ is fixed or tends to infinity. The case of at most two growing primes is already excluded. Call the three growing primes $q,r,s$; write their exponents in $n$ as $e,f,g$. After choosing a subsequence we can fix $f,g\le F$. Let $S$ contain 2 and the fixed residual primes. Put $H=e\log q$. The odd-row product theorem, with cutoff above the fixed residual primes and deleting all occurrences at $r,s$, gives $\log n\ll H$ and $v_q(Q)\to\infty$. For the latter conclusion one may delete any additional fixed number of occurrences at $q$. Thus $e\to\infty$ and $H\asymp\log n$. [Two growing primes](two_moving_residual.md) [Odd-row product theorem](odd_row_mass.md)

All odd rows have their successors supported on $S\cup\{q,r,s\}$. Write
$$
 q^e+1=A r^b s^c,\qquad r^f+1=B q^i s^j,\qquad s^g+1=C q^k r^l ,
$$
with $A,B,C$ even integers supported on $S$. The product of the odd parts divides $Q$, so $b,l\le f$, $c,j\le g$, and $i,k\le e$. For a fixed odd $p\in S$ dividing $q^e+1$, lifting the exponent in $q^{2e(p-1)}-1$ gives
$$
 v_p(q^e+1)\le v_p(q^{p-1}-1)+v_p(2e).
$$
The binary valuation of the row is at most $v_2(q+1)$. Consequently $\log A=O_S(\log q+\log(2e))=o(H)$. Interchange $r,s$ and pass to a subsequence so that $s$ is a direct recipient with $\log s\asymp H$; at least one of the two must be, since $b,c$ are bounded. We may fix $b,c,j,l$ as well as $f,g$.

Put $\epsilon_q=\log(1+q^{-e})$, $\epsilon_r=\log(1+r^{-f})$, $\epsilon_s=\log(1+s^{-g})$. Define
$$
 m=fg-jl,\quad t=gb+lc,\quad w=jb+fc.
$$
We have $m>0$: whenever there is an outgoing power in an odd row, the product of its moving powers is strictly smaller than its input, since the remaining factor is at least 2. In particular $j\log s<f\log r$ and $l\log r<g\log s$. Eliminate $\log r,\log s$ using the weights $m,t,w$ on the three rows. This gives
$$
 m\epsilon_q+t\epsilon_r+w\epsilon_s
 =m\log A+t\log B+w\log C-(me-ti-wk)\log q.
$$
The coefficient $me-ti-wk$ is positive by summing the three strict log-size inequalities with these weights. All weights are bounded. In Matveev's weighted real-logarithm bound, take the last base to be $q$. The product of the heights is $O_S(\log q)$ and the weighted exponent parameter is $O(e)$, since every absolute coefficient times the height of its base is $O(H)$. The left side is positive, and its negative logarithm is therefore $O(\log q\log(2e))$. Since $\epsilon_q,\epsilon_s\le\exp(-c_0 H)$ for a constant $c_0>0$, this forces $t>0$ and
$$
 \log r\ll\log q\log(2e).
$$
In particular $r^f<s$ for large indices and $j=0$. [Matveev's theorem](https://www.mathnet.ru/eng/im314) [Weighted parameter, Theorem 3.1](https://nyjm.albany.edu/j/2020/26-32v.pdf)

Eliminating just $s$ gives
$$
 L=g\epsilon_q+c\epsilon_s
   =g\log A+c\log C+\beta\log r-\alpha\log q,\qquad
 \beta=gb+cl=t>0,\quad\alpha=ge-ck>0.
$$
The same estimate with the additional prime $r$ gives $H\ll(\log r)(\log q)\log(2e)$ because $0<L\ll\exp(-c_0 H)$. Hence $e\ll(\log q)(\log(2e))^2$ and $\log e=O(\log\log(3q))$.

A return of $q^k$ in the row of $s$ obeys an additional integer bound. Modulo $q^k$, the product $(A r^b)s^c$ is 1, and $s^g$ is $-1$. Therefore $q^k\mid (A r^b)^{2g}-1$. The latter integer is positive. Its logarithm is $O(\log q\log(2e))$. We obtain $k=O(\log(2e))$ and likewise $i=O(\log(2e))$ by the size of $r^f+1$. In particular $\alpha\asymp e$. [Lean divisibility proof](three_residual_returns.lean)

## Even exceptional exponent

If $e$ is even, the odd prime $s$ divides a square plus one and hence is 1 modulo 4. The rows of $q,s$ each contribute just one to the required binary valuation $a+1$. The fixed odd bases in $S$ contribute a bounded amount; every other odd prime besides $r$ is a seed dividing $2^a+1$ and contributes at most two. The number of such seeds is $o(a)$ by the factorial bound for the number of distinct prime factors. It follows that $a=O(\log r)=o(H)$. [Seed valuation](seed_primes.lean)

The binary row supplies at most $O(a)$ logarithmic mass to $q^e$. The odd prime components outside $S\cup\{q,r,s\}$ have product dividing $2^a+1$, because those primes do not divide $Q$. The product of their successors is bounded by $(2^a+1)^2$, using $x+1\le x^2$. They too supply only $O(a)$. The contributions from $r,s$ total $(i+k)\log q=o(H)$. Since the total valuation supplied at $q$ is $e$, on a subsequence some *fixed* odd $p\in S$ has a row
$$
 p^d+1=U q^v r^z s^y,\qquad v\log q\gg H,
$$
with $U$ supported on $S$, $y\le g$, $z\le f$, and $\log(p^d)\asymp H$.

Use weights $gv+ky,\;cv+ey,\;\alpha$ on the rows of $q,s,p$, respectively. They cancel the coefficients of $\log q$ and $\log s$ from their three logarithmic identities. The resulting linear form uses only the primes of $S$ and $r$ and equals the positive weighted sum of $\epsilon_q,\epsilon_s,\log(1+p^{-d})$. It is at most $O(e)\exp(-c_1H)$ for some $c_1>0$. Every absolute coefficient times its prime's logarithm is $O(eH)$. If the coefficient at $r$ is nonzero, the weighted logarithm estimate bounds the negative logarithm of the form by
$$
 O\!\left(\log r\,\log(2+eH/\log r)\right)
 =O\!\left((\log q)(\log(2e))^2\right)=o(H).
$$
For the middle bound use $\log r\ll(\log q)\log(2e)$ and monotonicity of $x\log(2+y/x)$ in $x>0$. If $r$ has coefficient zero, the fixed-base bound is $O(\log(2eH))=o(H)$. Both contradict the upper bound on the positive form.

## Odd exceptional exponent

Since $q+1$ divides $q^e+1$ and $s>q+1$, write
$$
 q+1=U r^h,\qquad r^f+1=B q^i,
$$
where $U,B$ are fixed-support integers, both even, and $h\le f$. Put $\eta=\log(1+1/q)$. In $L$ replace $-\alpha\log q$ by $-\alpha\log(q+1)$. The result $L-\alpha\eta$ is negative for large indices, with absolute value $O(e/q)$. Its logarithms use only $S$ and $r$, with coefficient sizes $O(H)$. The usual logarithm bound gives
$$
 \log q\ll (1+\log r)\log(2H),\qquad
 \log r\gg\log q/\log\log(3q),
$$
where the preceding upper bound on $e$ was used. This also covers a zero coefficient at $r$.

We have $m_0=f-hi>0$, by $h\log r<\log q$ and $i\log q<f\log r$. Solving the latest two row identities for $\log q,\log r$ in the expression for $L$ gives
$$
 m_0 L=\log T+(f\alpha-\beta i)\eta+(h\alpha-\beta)\epsilon_r
$$
for a positive rational $T$ supported on $S$. Its prime exponents have polynomial size in $H$. For instance the substitution uses $\log q=(f\log U+h\log B-f\eta-h\epsilon_r)/m_0$. Both correction terms, even after multiplication by their coefficients, are smaller than every negative power of $H$, by the lower bound on $\log r$ and the bound on $\log e$. Hence the fixed-base estimate forces $\log T=0$.

Here $f\alpha-\beta i\gg e$ and $\beta$ is a fixed positive integer. If $h>0$, both surviving terms are positive for large $e$, making $m_0 L\gg e/q$, a contradiction. If $h=0$ and $i>0$, then $r^f+1=Bq^i\ge2q$, so $\epsilon_r\le1/(2q-1)$. The positive term of size $\gg e/q$ still dominates. Thus $h=i=0$. Now $r^f+1$ is supported on $S$, and $r$ grows. Finiteness of perfect powers with fixed smooth successor gives $f=1$. We are left with
$$
 L=\alpha\log(1+1/q)-\beta\log(1+1/r),\qquad q+1,\ r+1\text{ supported on }S.
$$
[Fixed smooth-successor lemma](binary_exponent_valuations.md)

Since $L$ is exponentially small in $H$, expansion to first order gives $r\sim\beta q/\alpha$. Using $\log(1+1/x)=x^{-1}(1+O(1/x))$ once more yields
$$
 \frac{\alpha(r+1)}{\beta(q+1)}=1+O(e/q).
$$
If the ratio differed from one, its logarithm would be a nonzero form over the fixed primes of $S$, the fixed integer $\beta$ and the single integer $\alpha\asymp e$. The usual logarithm estimate gives a lower bound $\exp(-O(\log(2e)\log\log(3q)))$ on its absolute value, since exponents at fixed primes are $O(\log q)$. One may remove from $\alpha$ all prime factors in the fixed support enlarged by those of $\beta$ and absorb them into the fixed-base coefficients. The remaining base, if greater than one, is then multiplicatively independent of the fixed primes. This lower bound is greater than the upper bound $O(e/q)$. Hence $\alpha(r+1)=\beta(q+1)$.

Finally set $Y=1/(r+1)$ and $t=\beta/\alpha<1$. Then $1/(q+1)=tY$. Strict concavity of $\log$ implies $-\log(1-tY)<-t\log(1-Y)$. Multiplying by $\alpha$ shows $\alpha\log(1+1/q)<\beta\log(1+1/r)$, contradicting $L>0$. [Lean strict concavity step](three_residual_returns.lean)

With two unbounded exponents among the three growing bases, the eliminated row weights can grow and both other primes can have small bases but large components. This proof uses bounded $f,g$ in the size separation and in the return-divisibility bound, and leaves that case open. The estimates are a written argument; the companion file verifies the two elementary steps cited above.
