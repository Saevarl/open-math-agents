# One large nonseed with unrestricted odd prime powers

**If a unitary perfect number has at most one prime above 61 outside $2^{v_2(n)}+1$ and $v_2(n)\le195$, then it is one of $6,60,90,87360$.** The odd exponents, the number of repeated odd primes and the exceptional prime are unrestricted.

The same four numbers give the complete list under the single-large-nonseed condition when every odd prime exponent is either one or even, with no bound on the binary exponent. Indeed if $a=v_2(n)>195$, the unique large nonseed $Q$ must have $w_Q\ge99$ by the binary weight bound. It cannot divide $s+1$ for any binary seed $s$, by the one-path return inequality. Its actual supplier is odd. An even exponent is impossible since $-1$ is a nonsquare modulo $Q\equiv3\pmod4$. A supplier with exponent one would have to be a seed: any other nonseed different from $Q$ is at most 61 and $Q$ cannot supply itself. Thus the supplier has odd exponent at least three. [Binary weight and path inequalities](seed_successor_weight.md)

Combining this computation with the classification for a single repeated odd prime yields a restriction on any further example with at most one nonseed above 61. Its binary exponent must exceed 195, at least two odd primes must repeat, and some odd prime $r$ must have odd exponent $e\ge3$ such that $Q\mid r^e+1$ and $Q\nmid r+1$. These implications allow other larger primes in the binary seed. [Single repeated odd prime](one_large_nonseed.md)

## The finite computation

For each $a$ through 195 verify the factorization of $B=2^a+1$ by multiplication and recursive Lucas primality certificates. Let $S$ be the union of its prime divisors and all primes through 61. In any solution every prime belongs to $S$ except possibly one $Q$. The program considers $S$ alone, all $61<Q\le2048$ by direct enumeration, and $Q\ge2049$ by the following integer bounds. The threshold 2048 only separates two computations. This proof does not assume a prior classification at that threshold.

For a candidate set of prime bases, the existing valuation argument lists exactly the exponents for which a row $p^e+1$ is supported there. In particular at every odd receiving prime $s\ne p$ its valuation is at most $v_s(p^{s-1}-1)+v_s(e)$. The binary part divides the binary part of $p+1$ for odd $p$. The product of these fixed local bounds is a computable $C_p$, and $p^e+1\mid C_p e$ is necessary. Once $p^e+1>C_pe$ it remains so for larger $e\ge1$ (the exceptional starting equality case at $p=2,e=1$ is handled explicitly). The binary row itself is fixed. [Valuation proof](smooth_support.md)

Call a component regular if its base belongs to $S$ and its row is supported on $S$. When $Q$ exists the binary row is regular. Every remaining component is either $Q^{e_Q}$ or a row hitting $Q$, so its value is at least $Q-1$. If $M$ is the product of regular components, $u$ the product of their successors and $l$ the number remaining, then

$$
0<1-u/(2M)\le l/Q.
$$

The regular-component search uses the binary valuation budget and upper bounds on remaining abundancy to enumerate all possible regular selections. At a complete selection it gives $Q\le 2Ml/(2M-u)$, using an upper bound on $l$. The search accepts the exact local prime list and the verified binary row for each $a$. Its proof only uses the allowed prime bases and the regular rows at each base. [Regular-component search and pruning proof](second_prime.md)

The required binary contribution at $Q$ is at least $w=\max(1,a+1-\sum_{p\in S,\ p>2}v_2(p+1))$, hence $2^w\mid Q+1$. Intervals through 100,000 can be scanned directly. Each larger surviving interval has a compulsory nonregular sender $p\le61$. For an integer upper bound $U$ on $Q$, let $k=|S|+1$ and $L=\max(U,\max S)$. Every exponent in a genuine solution is at most $E=4+2kL$: for a base $s$, the local bounds give $s^e+1\le e s^{2+kL}$, while $e\le 2^{e/2}$ at $e\ge4$. At the compulsory sender we therefore have

$$
p^{e_p}\le\left(\prod_{s\in S\setminus\{p\}}p^{v_p(s^{p-1}-1)}\right)(U+1)^{p-1}E^k.
$$

Here $(U+1)^{p-1}$ bounds the contribution from $Q^{p-1}-1$ and $E^k$ bounds the product of the exponents. The prime $p$ is odd. Enumerate its powers up to this cap, remove the $S$-part from each successor, and enumerate every exact integer root of the residual in the permitted interval. At a genuine nonregular row the residual is exactly a positive power of $Q$. All resulting candidates are screened by exact trial division before entering the finite-support search. The exterior row itself has to be $S$-supported and provide the required binary valuation.

The regular search visits 1,528,767 nodes. There are 2,562 complete cores surviving the interval and binary-weight bound for $Q\ge2049$. Across the direct and large-prime cases, 34,019 candidate exterior supports pass the exterior-row test; the final searches visit 55,429 nodes in total.

The last search verifies each candidate support by integer valuation balance starting at $B$. Completeness of this closure follows from the nontrivial cut property of the unitary identity. Exact multiplication verifies every reported solution. A separate prototype used a wider interval bound and a GMP perfect-power screen in its sender calculation. The published replay uses Python's integer arithmetic alone. [Cut lemma in Lean](support_cuts.lean) [Checker](one_nonseed_bounded_binary.py) [Binary factorizations](binary_seeds_195.json)

```sh
python3 research/Erdos1052/one_nonseed_bounded_binary.py
```

## A large repeated prime occurs at the supply of the exceptional prime

**The same four numbers are the complete list if all repeated odd bases are at most 61**, with arbitrary exponents and arbitrary binary exponent. More generally, in any further example with at most one nonseed $Q$ above 61, at least one of the following must hold:

- $Q$ itself repeats.
- Its unique supplier is a repeated seed above 61.
- Its unique supplier has base at most 61, and that supplier's row is divisible by some repeated seed above 61 as well as by $Q$.

The second and third conclusions concern the case where $Q$ is simple. All other large odd primes are seeds, and simple seeds are already fully supplied by the binary row. In all cases at least two odd primes must repeat by the single-repeated-base classification.

To prove this, the finite computation allows us to assume $a>195$, $v_2(Q+1)=w\ge99$. Suppose $Q$ is simple and its supplier has base $r\le61$. As shown above, its exponent $e$ is odd and at least three. If the third conclusion also fails, then $r^e+1=CQ$ where all prime factors of $C$ are at most 61. We rule this out even if arbitrarily many other large primes in $n$ repeat.

At each odd $s\le61$ different from $r$, the $s$-part of $r^e+1$ divides $s^{v_s(r^{s-1}-1)}$ times the $s$-part of $e$. For each of the 17 possible $r$ the checker verifies that $2^{v_2(r+1)}\prod_{s\le61,\,s\ne 2,r}s^{v_s(r^{s-1}-1)}<2^{90}$ over primes. Hence $C<2^{90}e$. Set $c=C+1$ and $k=\lfloor\log_2 e\rfloor$. For $k\ge70$, $c<2^{k+92}$. The same application of Bugeaud's Theorem 2 to $r^{2e}-c^2$ as in the single-base proof now uses $\log A_1<9$ and $\log A_2<2(k+92)$. The form is nonzero since $r^e=c$ would give $CQ=C+2$. We obtain

$$
w\le 2500(k+92)(k+3)^2+1,\qquad a\le4000(k+92)^3.
$$

We need a bound in the other direction that permits other repeated primes to have arbitrarily large bases. Every row except those at $r,Q$ is supported on $S$, by uniqueness of the supplier of $Q$. Here $|S|\le a+18$ since $B<2^{a+1}$ and all its prime divisors are odd. Its largest member is at most $B$. For every odd base $s\in S\setminus\{r\}$ the local valuation estimate used above therefore gives $e_s\le4+2(a+18)B<2^{2a}$. The product of the distinct bases in $S\setminus\{2\}$ divides $PB$ for $P=\prod_{2<p\le61}p<2^{76}$. Their contributions to the $r$-part of $2n$ are bounded by $(PB)^{60} 2^{2a(a+18)}$, using $r-1\le60$ and the same local valuation formula in the incoming direction. The binary row contributes at most $B$. The row $Q+1$ contributes at most $c$ to that prime power, since $C(Q+1)=r^e+c$, $r\nmid C$, and $e>v_r(c)$ when $k\ge70$. Thus

$$
e\le 2a(a+18)+60(a+77)+a+1+k+92\le 3a^2+k+92.
$$

Together the bounds would imply $2^k\le49{,}000{,}000(k+92)^6$. This is false at $k=70$, and each subsequent increment increases the right side by a factor less than two. We conclude $e<2^{70}$.

For odd $e$, an odd $s\le61$ can hit $r^e+1$ only when the order of $r$ modulo $s$ is 2 modulo 4. On a hit the exact $s$-part of the row is $s^{v_s(r^{s-1}-1)+v_s(e)}$. For each possible $s$ the checker tries absence or presence with an additional exponent $j_s\ge0$, retaining every case with $d=\prod s^{j_s}<2^{70}$. This enumerates a superset of the possible $C$ and requires $d\mid e$. The binary part is exactly $2^{v_2(r+1)}$. Test $r^e\equiv-C-1\pmod{2^{96}}$ by unique 2-adic lifting at each odd base. At these small bases the order at precision 96 exceeds $2^{70}$, so the possible exponent below the cap is unique. The 28,041,693 base/cofactor combinations give no candidate satisfying both that congruence and $d\mid e$. A second implementation enumerated the hit-prime subsets separately and solved the congruence using discrete logarithms to base 5. It reproduced both counts. This contradicts $w\ge99$. [Bugeaud application and lift derivation](one_large_nonseed.md) [Cofactor enumeration and lifting checker](one_large_odd_lifts.cpp)
