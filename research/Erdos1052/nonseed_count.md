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

## Keeping the reduced denominator gives a stronger scale

For bounded $E$, every fixed $0<\delta<1/2$ satisfies

$$
t_{2^{a^\delta}}\ \ge\ (1/2-\delta-o(1))\log_2 a.
$$

For each fixed positive rank $j$ and each fixed upper bound $E\le F$, the $j$-th largest prime outside $B$ is greater than $2^{c\sqrt{a\log a}}$ for every fixed $0<c<2^{-j-F/2}$ and sufficiently large $a$. These assertions allow the repeated odd prime powers themselves to have unrestricted size.

Here is a finite inequality also covering unbounded excess. Fix an integer $Y\ge3$. Let $m_Y$ count the small pure odd components with bases at most $Y$. Write $E_{\le Y}$ and $E_{>Y}$ for the odd exponent excesses in those two ranges, and $r_Y$ for the number of repeated odd bases at most $Y$. Set

$$
b=m_Y+E_{\le Y}+r_Y,\qquad H_*=1+2t_Y+E_{>Y}.
$$

Then

$$
a\ \le\ 2^{H_*}\left[b\log_2(4Y)+\log_2(2H_*)\right].
$$

First set aside all odd components with bases at most $Y$. Reduce their partial unitary abundancy product to lowest terms, with denominator $d$. The $k$ small odd primes together have $k+E_{\le Y}$ prime-factor occurrences in their denominators. At least $k-r_Y-m_Y$ different small rows have a simple base $p$ with an odd factor in $p+1$. Every such odd factor is at most $Y$. These rows use at least that many occurrences in total, counting multiplicity. The full unitary identity guarantees that the available valuation is never exceeded. Thus $\Omega(d)\le b$ and $d\le Y^b$.

Next set aside every seed component $s^{e_s}$ with $s>Y$ for which the odd part $d_s$ of $s^{e_s}+1$ has all prime factors at most $Y$. Such a seed has $d_s>1$, since a pure seed can only have base 3. The product of these $d_s$ divides $d$: each of its prime factors uses an occurrence in the original small denominator that the first set of rows has not yet paid. Consequently at most $b$ such seeds are set aside. Each costs a factor $s^{e_s}/d_s < 2^{w_s}\le4$ in passing to the next reduced denominator, because its $d_s$ cancels from $d$. The new reduced denominator is therefore at most $(4Y)^b$.

The remaining components consist of $2^a$, the $t_Y$ large nonseeds, and seed components whose successors spend at least one odd prime above $Y$. After accounting for the binary row, at most $t_Y+E_{>Y}$ odd prime-factor occurrences above $Y$ are available to all other rows: every large seed has already used at least one of its own slots. Thus the number $h$ of remaining components satisfies $h\le H_*$. Apply the component-size lemma to the reduced prefix numerator and denominator. The product of the remaining components includes $2^a$, which proves the finite inequality. This extension uses the written cancellation argument and the Lean-verified arbitrary-prefix size bound. Its denominator and count inequalities have also been checked on all five known examples at each integer cutoff from 3 through 315. [Arbitrary-prefix lemma](component_size.lean)

For $E\le F$ and $Y=\lfloor2^{a^\delta}\rfloor$, $b\le\pi(\lfloor\log_2(Y+1)\rfloor)+2F=O(a^\delta)$. If $t_Y\le\log_2 a$, taking logarithms of the finite inequality gives $\log_2 a\le 1+2t_Y+F+(2\delta+o(1))\log_2 a$. Larger $t_Y$ already satisfies the claim. For the fixed-rank version, suppose $t_Y\le j-1$ at $Y=\lfloor2^{c\sqrt{a\log a}}\rfloor$. Then $H_*\le2j-1+F$, while the prime number theorem gives $b\log_2(4Y)\le(2c^2+o(1))a$. The finite inequality would imply $1\le 2^{2j+F}c^2+o(1)$, a contradiction.

There is also a consequence for unbounded exponents at fixed small bases. In a family where every repeated odd base is at most a fixed $Y$ and the total number of nonseed primes is bounded, $H_*$ is bounded, and $m_Y$ and $r_Y$ are bounded. The finite inequality forces $E_{\le Y}\gg a$ as $a$ grows. Thus at least one of the finitely many small bases would have to occur to an exponent of order at least $a$.
