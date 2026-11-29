# Counting large primes outside the binary successor

Let $n$ be unitary perfect, $a=v_2(n)$, $B=2^a+1$, and $e_p=v_p(n)$. Let $E=\sum_{2<p\mid n}(e_p-1)$, with the sum over distinct odd prime divisors. Let $t_X$ count the odd primes of $n$ above $X$ that do not divide $B$.

For every fixed $A>0$, as $a$ tends to infinity,

$$
2t_{a^A}+E\ge (1-o(1))\log_2 a.
$$

In particular, for bounded $E$, at least $(1/2-o(1))\log_2 a$ distinct primes outside the binary successor exceed *any specified fixed power* of $a$. The bases of repeated odd components may be arbitrarily large. More generally, for $0<c<1$ set $X=a^{c\log(\log_2 a)}$. Then $2t_X+E\ge(1-c-o(1))\log_2 a$. Here $\log$ without a subscript is natural.

## Counting odd prime factors with multiplicity

Write $\Omega$ for the number of prime factors counted with multiplicity. Let $m$ count odd components $p^{e_p}$ for which $p^{e_p}+1$ is a power of two. Removing all powers of two in the unitary identity gives

$$
\Omega(B)+\sum_{2<p\mid n}\Omega(\operatorname{oddpart}(p^{e_p}+1))=\sum_{2<p\mid n}e_p.
$$

Each summand on the left at a nonpure component is at least one. Hence $\Omega(B)\le m+E$. Among the prime divisors of $B$, only 3 can have a pure successor: their binary weight is at most two, so a pure successor is at most four. Writing $t=t_2$, it follows that $m\le t+1$ and

$$
\omega(n)\le 1+t+\Omega(B)\le 2t+E+2.
$$

For any fixed $T,F$, only finitely many unitary perfect numbers have $t\le T$ and $E\le F$, by the fixed-support-cardinality theorem of Subbarao and Warren. The odd multiplicity bound, support bound, and finiteness conclusion all have Lean kernel proofs. [Lean proof](nonseed_count.lean) [Subbarao–Warren, Theorem 4](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf)

For $X\ge3$, a pure successor at a prime above $X$ is necessarily outside $B$. Moreover, a pure successor at any odd prime has $e_p=1$. An even exponent gives $p^{e_p}+1\equiv2\pmod8$ with $p^{e_p}+1>2$. For an odd exponent greater than one, $(p^{e_p}+1)/(p+1)$ is odd and greater than one. Thus each pure prime is $2^j-1$ with $j$ prime. At most $\pi(L)$ pure primes can occur through $X$, where $L=\lfloor\log_2(X+1)\rfloor$. The number $h$ of remaining components after setting aside all odd prime powers with bases at most $X$, counting $2^a$ among those remaining, consequently satisfies

$$
h\le1+2t_X+E+\pi(L).
$$

The Lean cutoff theorem uses the actual count of small pure primes before the bound by $\pi(L)$. [Lean cutoff theorem](nonseed_count.lean)

## An effective bound for the remaining components

Let $D$ be the product of the set-aside components and $H$ the product of their successors. List the remaining prime-power values in increasing order. If the smallest remaining value is $x$ and $j$ values remain, then $x+1\le2jD$. Indeed $H<2D$, so $1-H/(2D)\ge1/(2D)$. On the other hand,

$$
\frac{H}{2D}=\prod_{y\text{ remaining}}\left(1-\frac1{y+1}\right)
\ge1-\sum_y\frac1{y+1}\ge1-\frac{j}{x+1}.
$$

Adjoining $x$ multiplies $D$ by at most $2hD$. With $C=2h$, the quantity $CD$ at most squares at each step. In particular $n\le(2hD)^{2^h}$. Lean verifies this for an arbitrary fixed prefix and a sorted list of remaining positive components. [Lean proof](component_size.lean)

Let $W(X)$ denote the binary weight of the odd primes through $X$. The number of these primes is at most $W(X)$. The earlier disjoint-path bound gives $W(X)\le (L+1)(\pi(L)+3E)$, since at most $E$ odd primes repeat and their exponents sum to at most $2E$. Therefore

$$
\log_2 D\le (L+1)\big((L+1)(\pi(L)+3E)+E\big),\qquad
a\le 2^h\big(\log_2 D+\log_2(2h)\big).
$$

These are finite inequalities. To see the asymptotic result, it suffices to treat $2t_X+E\le\log_2 a$, since the other case already meets the claim. For both stated choices of $X$, $L$ is polynomial in $\log a$, $\pi(L)=O(\log a)$, and $h=O(\log a)$. The bracket in the last inequality is polynomial in $\log a$, so $h\ge \log_2 a-O(\log\log a)$. For $X=a^A$, $\pi(L)=o(\log a)$. For $X=a^{c\log(\log_2 a)}$, the prime number theorem gives $\pi(L)=(c+o(1))\log_2 a$. Substitution proves both claims. [Disjoint-path bound at a cutoff](divisor_paths.md)

This argument places a lower bound on the number of large prime factors in a possible infinite family. Proving the original conjecture still requires ruling out unbounded families meeting these constraints.
