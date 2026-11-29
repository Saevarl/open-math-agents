# When 5 or 7 is missing

Write $a=v_2(n)$ for a unitary perfect number $n$. Let $D$ consist of the repeated odd prime divisors other than 3, and put $H=\sum_{q\in D}1/q$. For $a\ge7$ the following bounds hold for every exponent of 3.

$$
5\nmid n\implies H>1/1100,\qquad
7\nmid n\implies H>1/1900.
$$

If $H\le1/3000$ and $v_3(n)\ge5$, the primes 5 and 7 occur to the first power. List the simple prime divisors above 3 congruent to 2 modulo 3 in increasing order. The first is 5, the second is 11, 17 or 23, and the third is at most 401. In particular these are absolute bounds when 3 is the only repeated odd prime, independent of its exponent. In that family the cases $v_3(n)=2,3,4$ at $a\ge7$ are already excluded. [Previous three-exponent bounds](exceptional_mass.md#the-exponents-2-3-and-4-at-3)

## The cost of removing other repeated primes

Use the unitary balance $(2^a+1)\prod_{p^e\parallel n,\ p>2}(p^e+1)=2n$. Consider the simple prime divisors $p>3$. Draw $t\to p$ whenever another such prime $t$ divides $p+1$. Each $t$ has at most one successor, since $v_t(2n)=1$. Each edge has $p\ge2t-1$. The product of $1+1/p$ over a forward path starting at $r$ is at most $(r+1)/(r-1)$ by telescoping. This uses Graham's increasing-prime construction and the path decomposition used by @adammcarter. [Graham](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf), [path estimate](divisor_paths.md)

Mark every vertex whose successor sum $p+1$ contains a prime from $D$, and all its descendants. Write $Z=\prod_{q\in D}(1-1/q)^{-1}$. Each directly marked integer $p+1$ has a unique expression as a power of 2 with positive exponent, times a power of 3, times a nontrivial integer supported on $D$, times a squarefree product of simple primes above 3. The last product is squarefree by the unitary balance. Summing reciprocals over all possible expressions gives
$$
 \sum_{p\ \mathrm{directly\ marked}}\frac1{p+1}
 \le 1\cdot\frac32\,(Z-1)\prod_{t\parallel n,\ t>3}(1+1/t)
 \le 3(Z-1).
$$
The descendants of each directly marked vertex form one path. Covering all marked components by these paths and using $\prod(1-x_i)\ge1-\sum x_i$ bounds their product by $1/[1-6(Z-1)]$ when the denominator is positive. The repeated components in $D$ contribute at most $Z\le1/(1-H)$. Hence the total cost of restoring all these factors is at most $1/(1-7H)$ for $H<1/7$. This extends the earlier marking argument by allowing the entire power of 3 in each source label. [Original marking argument](divisor_paths.md#divisibility-paths-and-removal-of-the-repeated-bases)

Every simple parent of a surviving vertex also survives. Each surviving $p+1$ is thus supported on 2, 3 and other surviving simple primes. Choose one simple parent whenever one exists. The resulting disjoint paths have roots $r$ with $r+1=2^i3^j$, $i\ge1$, $j\ge0$.

## Exact finite bounds on these paths

Set $Y=32768$. For each prime $p\le Y$ above 3, factor $p+1$ and recursively require every parent above 3. Discard $p$ if a forbidden prime occurs in this ancestry, a parent occurs twice in one factorization, or the ancestry of two parents intersects. In the last case the same simple prime would have to supply two successors somewhere before the paths join. If some primes are required, their ancestries also fix the successor of each parent they consume. Incompatible requirements give an empty case.

Process the remaining vertices in decreasing order. At $p$, multiply $1+1/p$ by the largest permitted continuation. Every possible next vertex $s\le Y$ has already been processed and satisfies $p\mid s+1$. If $p$ has no fixed successor, cover every next vertex $s>Y$ by $(u+1)/(u-1)$ with $u=\max(Y+1,2p-1)$. The empty continuation costs 1. A vertex with several parents may be included as a choice for each parent, giving an upper bound for any actual disjoint-path selection.

Multiply the resulting bounds for all surviving smooth roots below or equal to $Y$. For larger roots use the factor $1/(1-w)$, where
$$
 w=3-\sum_{i\ge1,\ j\ge0,\ 2^i3^j\le Y+1}\frac2{2^i3^j}.
$$
Indeed the full double geometric sum is 3, and each larger root path costs $(1-2/(r+1))^{-1}$. This calculation includes every larger smooth label, even when its predecessor is composite.

For $v_3(n)\ge5$ multiply by the binary and ternary factors bounded by $(129/128)(244/243)$. Before restoring the marked and repeated components, the following are upward-rounded bounds. A forbidden or required prime in this table refers to the surviving simple graph.

| Forbidden | Required | Upper bound |
|---|---|---:|
| 5 | — | 1.886459 |
| 7 | — | 1.992601 |
| 11, 17, 23 | 5, 7 | 1.950936 |
| All primes $2\bmod3$ from 11 through 401 except 11 | 5, 7, 11 | 1.994576 |
| Same range except 17 | 5, 7, 17 | 1.918430 |
| Same range except 23 | 5, 7, 23 | 1.872612 |

The enumeration uses exact fractions. A second computation factored each candidate by trial division, followed successors up from each smooth root, and rounded each path product upwards on a $2^{-58}$ grid. It gave the same six upper bounds to the displayed precision. [Executable certificate](three_smooth_sources.py)

For $H\le1/3000$ every member of $D$ exceeds 401. A prime through 401 present in $n$ therefore survives: no such prime or earlier ancestor can contain a member of $D$ in its successor sum. The last four table bounds are strictly below $2(1-7/3000)$, so the claimed second and third prime bounds follow.

## The other exponents at 3

When 3 is absent the earlier estimate is $H>5/27$. For $v_3(n)=2,3,4$ the earlier lower bounds are respectively $1/256,1/80,1/80$. [Absent 3](odd_binary_sources.md), [exponents 2, 3 and 4](exceptional_mass.md#the-exponents-2-3-and-4-at-3)

When $v_3(n)=1$, at most one simple prime $b\equiv2\pmod3$ occurs: its successor consumes the only 3. Remove that vertex temporarily. Every remaining good path starts at a Mersenne prime or has its root supplied by $b$. The Mersenne path cap is $M<1.321426$. The one good path that can use $b$ and the component at $b$ have the combined cap $C_b$ in the preceding source calculation. If 5 is missing then $C_b\le C_{11}$: for $b\ge17$ use the decreasing bound $(1+1/b)/(1-1/(2b))$. If 7 is missing its Mersenne root factor is omitted and $C_b\le C_5$. The resulting caps including 2 and 3 are below 1.987255 and 1.878158 respectively. Both comparisons are checked in the certificate. [Definition and proof of the individual path costs](exceptional_mass.md#separating-the-simple-primes)

For a missing 5 the larger cap, over the two cases $v_3(n)=1$ and $v_3(n)\ge5$, is below $2(1-7/1100)$. For a missing 7 it is below $2(1-7/1900)$. Restoring the removed factors now gives the two bounds on $H$.

This is a written proof with an exact arithmetic certificate. The companion Lean file treats the geometric sum over large roots and the path and marking inequalities. The entire enumeration and its application to unitary perfection are not formalized here. [Lean lemmas](three_smooth_sources.lean)
