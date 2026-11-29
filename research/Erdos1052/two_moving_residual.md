# Finiteness with two unrestricted residual prime bases

Write a unitary perfect number as $n=2^a m$ with $m$ odd, and put $Q=m/(2^a+1)$. **For each prescribed finite set of primes $R_0$, only finitely many examples have at most two distinct prime factors of $Q$ outside $R_0$.** All prime exponents are unrestricted. Consequently **there are only finitely many unitary perfect numbers with $\omega(Q)\le8$**.

For the consequence, when $a\ge23$ the five-prime deletion bound forces at least six bases. Upon deleting the five least, at most three remain, so the sixth least is strictly below $3\cdot 2^{30}$. Thus one can take $R_0$ to contain all odd primes below this fixed cutoff. For bounded $a$ finiteness was proved by Subbarao and Warren. Exact enumeration with eight residual bases gives only the five known numbers through $a=195$. The following finiteness proof does not classify the cases above that exponent. [Deletion bound and bounded enumeration](six_residual_bases.md) [Subbarao and Warren, Theorem 3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf)

## The two moving primes

Suppose there were an infinite sequence of distinct examples of the stated type. Pass to a subsequence with $a\to\infty$ and with each of the at most two bases outside $R_0$ either fixed or tending to infinity. The zero- and one-moving-prime cases have already been excluded. Let $q,r$ denote the two bases tending to infinity and let $S$ be the fixed set consisting of 2 and all remaining residual primes (enlarging it by $R_0$ has no effect). Set $e=v_q(n)$ and $f=v_r(n)$. Every odd component's successor is supported on $S\cup\{q,r\}$. If both $e,f$ stayed bounded, deleting a fixed number of occurrences from the primes of $Q$ above $\max S$ would leave 1, contradicting the odd-row product theorem. Thus after passing to a subsequence and interchanging the labels if necessary we have $e\to\infty$. [One-moving-prime argument](binary_exponent_valuations.md) [Odd-row product theorem](odd_row_mass.md)

For large $e$, the primitive divisor theorem supplies a prime of multiplicative order $2e$ for the base $q$. It divides $q^e+1$ and exceeds $\max S$. It must therefore be $r$, and $2e\mid r-1$. This use only requires the theorem for indices greater than six. [Zsigmondy, *Zur Theorie der Potenzreste*](https://doi.org/10.1007/BF01692444)

The exponent $e$ cannot be even along an infinite subsequence. If it were, $r\equiv1\bmod4$. Both $q^e+1$ and $r^f+1$ would contribute exactly one factor of 2. Each odd fixed base in $S$ contributes at most $v_2(p+1)$, and every other odd component has base dividing $B=2^a+1$, since every nonseed divides $Q$. Each such seed contributes at most two factors of 2. But $\omega(B)=o(a)$, by $(\omega(B)+1)!\le B<2^{a+1}$. This contradicts the required total binary valuation $a+1$. [Binary return of a seed](seed_primes.lean)

For all sufficiently large members $e$ is an odd prime. Indeed if odd $e$ were composite, it would have a proper divisor $d\ge\sqrt e$ with $e/d$ odd. A prime of order $2d$ for the base $q$ would divide $q^d+1$, hence $q^e+1$. It would exceed $\max S$ and differ from $r$, which already has order $2e$. This would require a third moving residual prime.

## The alternating quotient

The prime $r$ cannot divide $q+1$, as its order is $2e>2$. Thus $q+1$ is supported on $S$. Every prime divisor of the integer $(q^e+1)/(q+1)$ either is $e$ and divides $q+1$, or has order $2e$ for the base $q$. This follows from the alternating sum at $q=-1$ modulo a common prime, and the fact that $e$ is an odd prime. For large $e>\max S$ the exceptional possibility is excluded by the support of $q+1$. The quotient therefore is a power of $r$:
$$
 q^e+1=(q+1)r^b,\qquad 1\le b\le f .
$$
The upper bound follows because the entire odd part of the row divides $Q$. Also $r^b\equiv1\bmod q$. If $f$ tended to infinity on a subsequence, a primitive divisor in the reverse direction would give $\operatorname{ord}_q(r)=2f$, forcing $2f\mid b$. This contradicts $b\le f$. We may now fix $f$ and $b$ on an infinite subsequence. [Lean congruence](two_moving_residual.lean)

Write $r^f+1=Dq^c$, where $D$ is supported on $S$ and $0\le c\le e$. One has $bc<ef$. Equality would force $b=f$ and $c=e$. But then $r^f=(q^e+1)/(q+1)$ and $r^f+1<q^e$ for large $e$, ruling out $q^e\mid r^f+1$. [Lean strict inequality](two_moving_residual.lean)

## Eliminating the other prime from the logarithms

Consider the positive real linear form
$$
 \Lambda=b\log(r^f+1)+f\log(q+1)-ef\log q
       =b\log(1+r^{-f})+f\log(1+q^{-e}) .
$$
The second expression follows from the alternating quotient identity. Since $r^f\ge r^b=(q^e+1)/(q+1)>q^{e-2}$, it gives $0<\Lambda\le(b+f)q^{-(e-2)}$.

In the first expression expand $r^f+1=Dq^c$ and the $S$-integer $q+1$ into their prime factors. The logarithms remaining are precisely among the fixed primes of $S$ and the single moving prime $q$. The coefficient of $\log q$ is $bc-ef\ne0$. Take $q$ as the last base in Matveev's weighted bound. For every coefficient $u_p$ at a fixed prime, $|u_p|\log p=O_f(e\log q)$ by the sizes of $r^f+1$ and $q+1$. The same holds for the last coefficient times $\log q$. Consequently with $A_p=\log p$ the weighted exponent parameter
$$
 B'=\max\left(1,\max_p\frac{|u_p|A_p}{\log q}\right)
$$
is $O_f(e)$. Distinct rational primes are multiplicatively independent and all the logarithms are real. Matveev's theorem therefore yields
$$
 -\log|\Lambda|\ \le\ C_{S,f}(\log q)\log(2e).
$$
Combining the bounds and dividing by $\log q$ gives $e-2\le C_{S,f}\log(2e)+O_f(1)$, contradicting $e\to\infty$. This proves both finiteness statements. The denominator $\log q$ in $B'$ is needed to make the last inequality uniform in $q$. [Matveev's theorem](https://www.mathnet.ru/eng/im314) [Bilu, Gómez, Gómez and Luca, Theorem 3.1 and equations (12)–(13), giving the weighted form and a one-variable application](https://nyjm.albany.edu/j/2020/26-32v.pdf)

The written proof uses the published primitive-divisor and logarithm estimates. The two elementary arithmetic steps cited above have been checked by Lean. The argument leaves a distinct obstruction with three moving residual primes: a large cyclotomic quotient can have two different moving prime divisors, so the row need no longer supply the single power $r^b$ used to eliminate $r$.
