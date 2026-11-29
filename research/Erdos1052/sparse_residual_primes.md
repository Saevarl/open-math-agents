# How many primes can have short successor closures?

Write $n=2^a m$ for a unitary perfect number, with $m$ odd, and $Q=m/(2^a+1)$. For $p\mid Q$ let $k_n(p)$ count the distinct primes reachable from $p$, including $p$, when each prime $v$ sends an edge to every odd prime divisor of $v^{v_v(n)}+1$. All these primes divide $Q$.

**For each fixed $L$, the number of distinct primes $p\le X$ that can have $k_n(p)\le L$ in even one unitary perfect number is at most a power of $1+\log X$, with effective constants depending only on $L$.** The bound counts primes across all possible $n$, and allows unbounded $\omega(Q)$.

There is also a bound as the closure size grows. Fix $0<\eta<1$. Include a prime $p$ in $S_\eta$ if it occurs in some $Q$ with
$$
 k_n(p)\le (1-\eta)\log_2(\log p).
$$
Include 2 as well. Then $|S_\eta\cap[1,X]|=X^{o(1)}$, and $\sum_{p\in S_\eta}p^{-s}<\infty$ for every real $s>0$. Throughout this note $X^{o(1)}$ as an upper bound means $O_\varepsilon(X^\varepsilon)$ for every $\varepsilon>0$. In particular, outside this single sparse set, a residual prime in *any* unitary perfect number forces a closure of more than $(1-\eta)\log_2(\log p)$ distinct residual primes in that same number.

## A finite system of successor rows determines the underlying bases

Fix positive integer exponents $e_i$, nonnegative integers $b_{ij}$, and real multipliers $d_i\ge2$ on a finite labelled set. The system
$$
 (x_i^{e_i}+1)/d_i=\prod_j x_j^{b_{ij}}
$$
has at most one real solution with every $x_i>1$.

Indeed, for $z>1$, $t>1$ and $d\ge2$, strict convexity of the power function at $z,1$ gives
$$
 ((z+1)/d)^t=(2/d)^t((z+1)/2)^t<(z^t+1)/d .
$$
If $x,y$ are solutions and any $y_i>x_i$, choose $r$ attaining $t=\max_i\log y_i/\log x_i>1$. Then $y_r=x_r^t$ and $y_j\le x_j^t$ for all $j$. Row $r$ would give
$$
 (y_r^{e_r}+1)/d_r=\prod_j y_j^{b_{rj}}
 \le ((x_r^{e_r}+1)/d_r)^t<(y_r^{e_r}+1)/d_r.
$$
Hence $y\le x$ coordinatewise, and reversing the solutions gives equality. Lean checks this full uniqueness statement, including the real power inequality. [Lean proof](residual_row_uniqueness.lean)

## Counting the possible integer data

Number the $k=k_n(p)$ vertices with $p$ first, for example sorting the others increasingly. Set $e_i=v_{p_i}(n)$, $b_{ij}=v_{p_j}(p_i^{e_i}+1)$, $h_i=v_2(p_i^{e_i}+1)$, $d_i=2^{h_i}$, $P=\prod_i e_i$, $E=\max_i e_i$. The row weights at root $p$ and the successive estimates from Matveev give, with an effective absolute constant $c$,
$$
 W\log 2\le2P\log p,\qquad
 y\le M\big(c(k+2)^2+2\log(1+\log p)+\log(1+y)\big),
 \qquad y=\log E,\quad M=2^{k-1}.
$$
The weighted sum $W$ includes every $h_i$ with an integer weight at least one. These estimates use only the reachable rows and their abundance and valuation budgets. [Row weights](residual_row_matrix.md) [Successive logarithm estimates](bounded_residual_support.md)

For a sharper explicit bound on $y$, use $\log(1+y)\le\log(2M)+(1+y)/(2M)-1$. For $p\le X$ this yields
$$
 \log E\le c_1 2^k\big((k+2)^2+\log(1+\log X)\big).
$$
Every $b_{ij}\le e_j\le E$ by its column budget. Each $h_i$ is at most $3E^k\log X$ by the bound on $W$. With $T$ an integer upper bound on $E$ obtained by rounding the exponential of the preceding display upwards, the number of possible labelled data sets is at most
$$
 T^k (1+T)^{k^2} (1+3T^k\log X)^k.
$$
Uniqueness makes each data set account for at most one value of $p$. Summing over $1\le k\le L$ and increasing an effective absolute constant gives the following bound for the logarithm of one plus the number of primes:
$$
 c_2 (L+2)^2 2^L\big((L+2)^2+\log(1+\log X)\big),\qquad X\ge3,\ L\ge1.
$$
This is $O_L(1+\log(1+\log X))$ for fixed $L$. For $L=\lfloor(1-\eta)\log_2\log X\rfloor$ it is $O_\eta((\log\log X)^4(\log X)^{1-\eta})=o(\log X)$. These estimates prove both prime counts. Summing by dyadic intervals proves convergence of every stated prime sum.

## A counting bound when the full residual support grows

Let $S$ denote $S_\eta$, or 2 together with the primes admitted by any fixed closure cap $L$. Define $J(n)$ as the part of $Q$ composed of primes outside $S$, counting all their multiplicities. For $0\le\delta\le1$,
$$
 \#\{n\le X:\ n\text{ unitary perfect},\ J(n)\le X^\delta\}
 \ll_{S,\varepsilon} X^{\delta+\varepsilon}\quad(\varepsilon>0).
$$
In particular the count is $X^{o(1)}$ when every residual prime has a closure of size at most $L$, even when the total number of residual primes is unbounded. The same conclusion holds if every residual prime meets the growing threshold defining $S_\eta$.

To see this, write $j(y)$ for the part of any integer $y$ supported outside $S$. For any $s>0$ and $t\ge0$ with $s+t>1$,
$$
 \sum_{y\ge3}(y-1)^{-s}j(y)^{-t}
 \le 2^s\prod_{p\in S}(1-p^{-s})^{-1}\sum_{v\ge1} v^{-s-t}<\infty.
$$
Indeed write $y=uv$, where $u$ is supported on $S$ and $v=j(y)$. The Euler product converges by the prime sum. The odd successors $y_i=p_i^{e_i}+1$ are distinct. They determine the odd components, and $\prod_i j(y_i)=J(n)$ by the row identity. Summing over all finite sets of distinct integers $y\ge3$ and all binary exponents majorizes the series
$$
 \sum_{n\ {\rm unitary\ perfect}} n^{-s}J(n)^{-t}
 \ \le\ \sum_{a\ge1}2^{-as}\prod_{y\ge3}\big(1+(y-1)^{-s}j(y)^{-t}\big)<\infty .
$$
For $0<\varepsilon<1$, choosing $s=\varepsilon$ and $t=1$ gives the counting bound. This estimate still allows infinitely many solutions supported on the sparse prime set, as well as solutions with large $J(n)$. It does not provide a uniform bound for Erdős #1052.
