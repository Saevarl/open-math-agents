# Integer weights for the successor rows of any residual prime

Let $n=2^a m$ be unitary perfect, with $m$ odd, and put $Q=m/(2^a+1)$. Start at any prime $p\mid Q$. From each encountered prime $v$ follow all the odd prime divisors of its successor $v^{e_v}+1$, where $e_v=v_v(n)$. Write $T$ for the resulting finite set of primes, including $p$. All of them divide $Q$, since the product of the odd rows is $2^{a+1}Q$. Put $k=|T|$ and $P=\prod_{v\in T}e_v$.

There exist integers $1\le d\le P$ and $1\le w_v\le P/e_p$ satisfying the exact identity
$$
 2^W=p^d\prod_{v\in T}(1+v^{-e_v})^{w_v},
 \qquad W=\sum_{v\in T} w_v v_2(v^{e_v}+1).
$$
The weights are positive at every reachable prime. Their bounds depend only on the exponents in $T$; the number and sizes of simple primes in $T$ have no effect on $P$. In particular $p^{e_p}<2^{(a+1)P}$ since $W\le(a+1)P/e_p$.

For the fifth known unitary perfect number, start at $p=5$. Its reachable rows are $5^4+1=2\cdot313$, $313+1=2\cdot157$, $157+1=2\cdot79$, and $79+1=2^4\cdot5$. Here $P=4$, all four weights equal one, $d=3$, and the identity is
$$
 \frac{128}{125}=\frac{626}{625}\frac{314}{313}\frac{158}{157}\frac{80}{79}.
$$
In general $k\le W<d\log_2 p+P/e_p$ because every reachable row contributes at least one binary factor and the product of all the odd abundancy factors is less than two.

There is an absolute effective restriction on the smallest reachable component:
$$
 \min_{v\in T} e_v\log v
 \ \le\ \log(kP)+10^{10}\log p\,(1+\log P).
$$
In addition, if the starting prime $p$ is the smallest in $T$, then
$$
 \min_{v\in T}e_v\ <\ 2\cdot10^{10}(1+\log P).
$$
In particular if all these exponents are equal to $E\ge2$, then $k>(E/(2\cdot10^{10})-1)/\log E$. More generally, for a bounded number of growing primes outside a prescribed finite set, the smallest of their exponents is $O(1+\log E_{\max})$ with a constant depending on that set and the number of primes. The effective bound above with an absolute constant applies when following *all* odd successors.

## Constructing the integer weights

Index rows and columns by $T$, and put $b_{uv}=v_v(u^{e_u}+1)$. There are no diagonal entries in $b$. Each column obeys $\sum_u b_{uv}\le v_v(Q)\le e_v$. Put
$$
 M=\operatorname{diag}(e_v)-b,\qquad D=\det M.
$$
The off-diagonal part $b$ is nonnegative. For the positive vector $x_v=\log v$,
$$
 \sum_v b_{uv} x_v
 =\log\big((u^{e_u}+1)/2^{v_2(u^{e_u}+1)}\big)<e_u x_u.
$$
Thus $L=\operatorname{diag}(1/e_u)b$ has norm strictly below one in the maximum norm with weights $x_u$; its norm is $\max_u (Lx)_u/x_u$. The geometric series proves that $M^{-1}=(\sum_{j\ge0}L^j)\operatorname{diag}(1/e_v)$ is entrywise nonnegative. Its $(p,v)$ entry is positive for every $v\in T$, by the path from $p$ (the term $j=0$ works at $p$). Also $D>0$: the continuous determinant of $\operatorname{diag}(e)-t b$ is nonzero for $0\le t\le1$ and is positive at zero.

Every square minor of the column-normalized matrix $M\operatorname{diag}(1/e_v)$ has absolute value at most one. To see this, use the column budget to express column $v$ as a convex combination of the coordinate vector $\mathbf e_v$ and the vectors $\mathbf e_v-\mathbf e_u$ with weights $b_{uv}/e_v$ on the latter. The determinant is multilinear in the columns, also after restricting to any selected rows. Every determinant in the resulting convex combination is $0$ or $\pm1$. Indeed a column with zero or one nonzero entry allows expansion and induction; if all columns have two entries, they have opposite signs and the sum of the rows vanishes. This also proves the empty-minor bound.

Rescaling gives $1\le D\le P$, and each cofactor deleting column $p$ has absolute value at most $P/e_p$. Take $d=D$ and $w_v=(\operatorname{adj}M)_{pv}=D(M^{-1})_{pv}$. These are positive integers within the claimed bounds. The equation $wM=D\mathbf e_p^{\,t}$ cancels every odd prime except $p$ upon multiplication of the row identities. This proves the displayed formula. [Lean cofactor cancellation](residual_row_matrix.lean)

## The two-logarithm estimate

Write $\Lambda=W\log2-D\log p$. The identity shows $\Lambda>0$ and
$$
 \Lambda=\sum_{v\in T}w_v\log(1+v^{-e_v})
 \le P\sum_{v\in T}\log(1+v^{-e_v})<P\log2.
$$
The last strict inequality follows by allowing all odd components in the unitary identity. Thus $W\log2\le2P\log p$ and $D\le P$. In Matveev's weighted estimate for the two independent positive rational bases $2,p$, take the last height to be $\log p$. The weighted exponent parameter is at most $2P$, regardless of $p$. The real, degree-one specialization gives
$$
 -\log\Lambda < 10^{10}\log p\,(1+\log P).
$$
For example in the cited Theorem 3.1 one can use $C(2)<10^7$, $C_0<30$, $W_0<3(1+\log P)$, and $\Omega=(\log2)(\log p)$. Combining this bound with $\Lambda\le kP\exp(-\min_{v\in T}e_v\log v)$ gives the component bound. [Matveev's original paper](https://www.mathnet.ru/eng/im314) [Explicit weighted estimate, Theorem 3.1](https://nyjm.albany.edu/j/2020/26-32v.pdf) [Lean weighted-loss inequality](residual_row_matrix.lean)

For the exponent bound at a smallest prime $p$, let $h=\min_{v\in T}e_v$. The claim is immediate for $h=1$. Otherwise, by the integral test,
$$
 \Lambda \le P\sum_{j\ge p}j^{-h}
 \le P(p^{-h}+p^{1-h}/(h-1))\le 2P p^{1-h}.
$$
The same lower bound on $\Lambda$ yields the stated constant, independently of $k$.

If a fixed finite set $S$ containing 2 is to be ignored, follow only primes outside $S$ and put the entire $S$-part of each row in place of its binary factor. Its value is still at least two, so the weights and all minor bounds are unchanged. The linear form now uses the fixed primes of $S$ together with the starting prime $p$. Each fixed prime has a nonnegative coefficient, so its coefficient times its logarithm is at most $D\log p+\Lambda\le2P\log p$. The same weighted estimate therefore gives the bounds with a constant depending only on $S$ replacing $10^{10}$ (enlarged if necessary). Taking $p$ least among the primes outside $S$ gives the final exponent restriction, using $\log P\le k\log E_{\max}$.

For an infinite family with bounded residual support, the odd-row product theorem forces a growing residual prime with unbounded exponent. The matrix inequality now shows that the exponents on growing residual primes cannot all lie between $E_{\max}^{\varepsilon}$ and $E_{\max}$ for any fixed $\varepsilon>0$ as $E_{\max}\to\infty$. Unequal and widely separated exponents remain possible. [Odd-row product theorem](odd_row_mass.md)
