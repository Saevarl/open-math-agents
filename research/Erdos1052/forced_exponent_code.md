# Counting unitary perfect numbers by their exponents

Let $U(X)$ count the positive unitary perfect numbers at most $X$. For all integers $X\ge1$ and $y\ge2$,
$$
 U(X)\le (1+\lfloor\log_2 X\rfloor)^{y+1}\,2^{\lfloor\log_{y+1}X\rfloor}.
$$
In particular $\log U(X)\le(\log 2+o(1))\log X/\log\log X$ as $X\to\infty$. Both the decoding theorem and the displayed finite bound have Lean proofs for the original predicate `Erdos1052.IsUnitaryPerfect`. Their axiom audits return propositional extensionality, classical choice and quotient soundness. [Lean proof](forced_exponent_code.lean) [Support-cut lemma](support_cuts.lean)

A component is a full power $p^{v_p(n)}$. Start with the binary component of $n$, which exists by the parity theorem for unitary perfect numbers. Keep the set $T$ of processed bases, their product of components $D$, and their product of successors $S=\prod_{p\in T}(1+p^{v_p(n)})$. Every prime factor of $S$ divides $2n$. Every proper nonempty $T$ has a successor prime outside $T$ by the support-cut lemma. Thus the least prime factor of $S$ outside $T$ identifies a new base using only the preceding data. When none exists, $D=n$.

Record $v_p(n)$ for all integers $p\le y$ (set it to zero for nonprimes). During the deterministic traversal record only the exponents belonging to larger primes, in order. Each table entry is at most $\lfloor\log_2 X\rfloor$. If the list sums to $s$, the product of its components is at least $(y+1)^s$, so $s\le M=\lfloor\log_{y+1}X\rfloor$. Prepending $M+1-s$ embeds these lists in the compositions of $M+1$. There are $2^M$ such compositions. Decoding recovers $n$ from the table and list, giving the stated bound. Taking $L=\log X$ and $y=\lfloor L/(\log L)^3\rfloor$ gives the asymptotic form. In particular $\sum_{n\text{ unitary perfect}} n^{-s}$ converges for every real $s>0$, by summing over dyadic intervals. These estimates allow an infinite sequence of sufficiently sparse solutions.

## Counting with a bound on the binary exponent

Write $n=2^a BQ$, $B=2^a+1$. Let $R$ be the primes $p\mid Q$ for which $p^{v_p(n)}+1$ has an odd prime factor. For each fixed $K$ the number of solutions with $a\le A$ and $|R|\le K$ is $O_K((1+A)^{2K+1})$. This written consequence permits arbitrarily many prime factors of $Q$ outside $R$.

In fact a prime $t\mid Q$ outside $R$ occurs to the first power and $t+1=2^h$. For even exponent $e>0$ the successor $t^e+1$ is $2\bmod8$; for odd $e>1$ the quotient $(t^e+1)/(t+1)$ is odd and greater than one. The sum of the binary valuations of all odd successors is $a+1$, so the product of the terminal primes is at most $2^{a+1}$. Every remaining odd component outside $R$ divides $B$ unless it is one of those terminal primes. The product $D$ of all components outside $R$, including $2^a$, is at most $2^a B2^{a+1}$. With $k=|R|\ge1$ the completion bound gives $n\le(2kD)^{2^k}$; for $k=0$ one has $n=D$. Consequently $\log_2 n=O_K(a+1)$. [Component completion bound](component_size.lean)

Knowing $a$, default to the exponent $\max(1,v_p(B))$ whenever the traversal forces a new odd prime $p$. Every deviation belongs to $R$: if $v_p(n)$ is larger, then $p\mid Q$ and $v_p(n)\ge2$, which precludes a purely binary successor. The traversal has at most $a+1$ odd steps, and each exponent is at most $\log_2 n$. Recording up to $K$ pairs of step index and replacement exponent and recording $a$ gives the polynomial bound. The same argument gives $O_K((1+\log X)^{2K+1})$ below a value cutoff $X$ when only the number of deviations is bounded by $K$.

## Exhaustive enumeration with a value cutoff

The executable uses an equivalent choice of forced prime. Write $u/v=2D/S$ in lowest terms. For a completion $n=Dm$, the residual product of abundancy factors is $u/v=\sigma^*(m)/m$. Thus $v\mid m$ and $\gcd(v,D)=1$. With rows still missing, $D<S<2D$, so $1<u/v<2$ and $v>1$. Select a prime $p\mid v$ and branch over all full powers $z$ of $p$ divisible by $p^{v_p(v)}$ for which $Dz\,(v/p^{v_p(v)})\le X$. Update the quotient to $uz/(v(z+1))$ in lowest terms. The binary starting condition is $2^a(2^a+1)\le X$. Each accepted leaf satisfies the original product identity, and each solution follows a unique branch. If $v_2(u)=1$, precisely one odd component remains; its reduced fraction is $(m+1)/m$ and therefore $m=v$. The code verifies that $v$ is a prime power before accepting this case. [Exact enumeration](value_bound.py)

At $X=10^{60}$ the implementation visited 316,465,246 states and found $6,60,90,87360,146361946186458562560000$. A direct sum over all unitary divisors through 50,000 agreed with the traversal, including tests immediately below and at the first three solutions. Wall established the fifth number. Graham used forced successor primes for squarefree odd parts. The counting proof above uses an exponent list to handle unrestricted odd parts. [Wall](https://doi.org/10.4153/CMB-1975-021-9) [Graham](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

To replay the Lean file, compile `support_cuts.lean` with `lean -o support_cuts.olean` in the project's Lean environment and add the directory containing that object to `LEAN_PATH`. Run the search using ordinary Python 3 with GNU `factor` available and assertions enabled, for example `python3 research/Erdos1052/value_bound.py 1000000`.
