# Finite searches for the odd and highly even binary exponents in the 3⁷ family

Suppose $n=2^a3^7\prod_{p\in P}p$ is unitary perfect, where $P$ is a set of distinct odd primes other than 3. The [replay program](three_seven_search.py) uses integer arithmetic and the Python standard library. It examines the cases where $a$ is odd and where $2^{20}\mid a$. The latter case uses only congruences for an unknown prime divisor. It requires no table of Fermat factors.

The initial support is $23,137,547$. The equalities $3^7+1=4\cdot547$, $547+1=4\cdot137$, and $137+1=6\cdot23$ force all three primes. They also account for the unique source of each of them. The balance equation is
$$
 (2^a+1)2188\prod_{p\in P}(p+1)=2^a4374\prod_{p\in P}p.
$$
In this family $a\ge262$ by the checked theorem [lower_e7](https://github.com/lefttosolve2/open-math-agents/blob/a10b98857f1e833b98a143bdf3006a874ae8f466/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean). In the odd case, $3\mid 2^a+1$, so at most six factors of 3 occur in the successors $p+1$ combined.

## Reserving a prime divisor before it enters the search

For $2^{20}\mid a$, put $t=v_2(a)$. The Fermat number $F_t=2^{2^t}+1$ divides $2^a+1$ and is 2 modulo 3. It has an odd prime divisor $q\equiv2\pmod3$. The order of 2 modulo $q$ equals $2^{t+1}$, because $2^{2^t}\equiv-1\pmod q$. The existence of such a prime for every positive multiple of $2^j$, $j\ge1$, is proved in Lean in [fermat_seed.lean](fermat_seed.lean). Consequently $q\equiv1\pmod{2^{21}}$ and $q\ge2^{21}+1$.

This $q$ is simple. Its presence in $2^a+1$ already uses its full exponent, so $q$ divides none of the other successors. Removing $q$ from $P$ therefore preserves successor closure among the remaining simple primes, and the remaining successors spend at most six factors of 3, because $3\mid q+1$. The abundancy of $P$ is exactly $(q+1)/q$ times that of $P\setminus\{q\}$. The [deleted divisibility lemma](https://github.com/lefttosolve2/open-math-agents/blob/a10b98857f1e833b98a143bdf3006a874ae8f466/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R3.H1.R1.lean) gives the corresponding integer divisibility.

During the search, record whether a selected prime could be this $q$ using the two congruences alone. Until the first match, the actual $q$ would have to be outside the selected set. At a node with least possible remaining prime $L$, charge at most $1+1/\max(L,2^{21}+1)$ for this $q$ and reserve one factor of 3. Apply the usual path bound to the other remaining primes. Their allowed small divisors are the open primes of the same selected set, since the deleted prime is never a divisor of their successors. After a match, the search can use the unrestricted seven-factor bound. Treating every congruence match as a possible seed weakens the pruning and preserves actual solutions.

## Search and checks

Let $S$ be the product of the successors of selected primes and $V$ the product of the primes themselves. A node with $2188S\ge4374V$ is impossible. The search advances through $[N,2N-1)$, starting at $N=3$. All odd prime divisors of $p+1$ other than 3 have already been selected when $p$ is considered, because they are at most $(p+1)/2$. They can occur in only one successor each and only once in that successor. Thus the odd part of $p+1$ is a power of 3 times a subset product of the open simple primes. This generates the options for the window. A gcd with the product of small primes or a failed Fermat test certifies compositeness. Allowing a composite to pass the tests can only increase the search.

For the lower-abundancy exclusion the program uses the Graham path bound in the [dyadic reductions](https://github.com/lefttosolve2/open-math-agents/blob/a10b98857f1e833b98a143bdf3006a874ae8f466/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean). Each open divisor or unreserved factor of 3 contributes at most $(L+1)/(L-1)$ to the product over the remaining paths. The paths ending at Mersenne primes together contribute at most $(M+1)/(M-3)$, where $M$ is a lower bound on the least eligible Mersenne prime. The program uses the Mersenne primes through exponent 127 to improve $M$; above that list it uses $L$. At each node $L$ is the minimum of the remaining live options, or the beginning of the next window if there are none. The binary factor contributes at most $1+2^{-256}$. The strict inequality in the program discards a branch only if this upper bound on the completed product is too small.

The reference computation visits 18,394,402 nodes in the odd case and 34,205,047 nodes in the $2^{20}\mid a$ case. Both searches start from the same three anchors. These counts are search nodes and the two families of binary exponents are unbounded.

The odd search adapts the dyadic checks and path arguments from @aroth01 and the unitary-balance reductions from @adammcarter. The search adding a reserved prime for all $2^{20}\mid a$ uses the seed-deletion observation also present in @nocluetoday's singleton-seed reduction. These are numerical exhaustions. The full Lean replay for the odd search is in progress. The reserved-prime search still needs its complete Lean soundness proof and kernel replay.
