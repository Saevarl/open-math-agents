# Ten odd primes congruent to 2 modulo 3 from the exponent at 3

Let $n$ be unitary perfect, let $e=v_3(n)$ be an odd multiple of 19, and put
$$
 H=\sum_{q>3,\ q^2\mid n,\ q\text{ prime}}1/q .
$$
If $H\le2^{-19}$, then **at least ten distinct odd prime divisors of $n$ are 2 modulo 3**. At least eight such divisors are simple and at most 401. If exactly ten occur, at least one exceeds 401. In particular the prime-count conclusions hold when 3 is the only repeated odd prime. The exponent $e$ and the binary exponent $a=v_2(n)$ can vary. [Exact certificate](nineteen_prime_count.py)

Since $3^{19}+1$ divides $3^e+1$, its odd factors 2851 and 101917 divide $n$. Every prime above 3 through 101917 is simple if present by the bound on $H$. Factoring their successors recursively gives the set
$$
 C=\{5,7,11,13,23,31,131,389,2851,101917\}.
$$
Each member of $C$ has already been used once as a divisor of the seed or of another forced successor. The known factorization at exponent 19 is due to @adammcarter. The same closure for all odd multiples of 19 is checked in Lean. The successors of these ten primes use 21 powers of 2. The ternary successor uses two more, so $a+1\ge23$. [Earlier exact-exponent reduction](https://github.com/lefttosolve2/open-math-agents/blob/a10b98857f1e833b98a143bdf3006a874ae8f466/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean), [Lean closure and binary restriction](three_bad_primes.lean)

If $a$ were an odd multiple of 9, then $19\mid2^9+1\mid2^a+1$. The two distinct successors $19+1$ and $389+1$ would both spend the simple prime 5. Consequently $v_3(2^a+1)\le2$, by the odd-exponent lifting formula and the absence of any charge at even $a$.

Remove all repeated bases above 3 and the simple primes whose successors use one of them, together with all descendants of these marked vertices. The removed components cost at most $(1-7H)^{-1}$ in abundancy. Every simple prime through 401 in the actual support survives removal, since all its ancestors are smaller and all bases above 3 through 401 are simple. The same holds for $C$. The binary factor and the restoration cost together are at most
$$
 \frac{1+2^{-22}}{1-7\cdot2^{-19}}<1+2^{-16}.
$$
The ternary factor lies between 1 and $1+3^{-19}$. [Marking bound](three_smooth_sources.md)

Use the source graph through 32768, excluding vertices whose successors would reuse an already spent prime in $C$. Omitting 17 gives an upper bound below 2; hence 17 also occurs. The six required primes 2 modulo 3 are now $5,11,17,23,131,389$. For every choice of up to two further such primes through 401, close the chosen set under successor factorization, exclude all other such primes through 401, and apply the same graph bound. Among these choices just four pairs survive:
$$
 \{47,53\},\quad\{47,71\},\quad\{53,71\},\quad\{53,107\}.
$$
This proves the assertion of at least eight small simple primes, and lists all possibilities if there are exactly eight. The finite graph allows every unseen smooth root and bounds its full path. [Graph estimate](three_smooth_sources.py), [pair checks](nineteen_prime_count.py)

With exactly eight through 401 and at most nine in total, the surviving graph can contain at most one additional prime 2 modulo 3, of any size and any ternary charge. Use the previous dyadic enumeration with one place for that prime, allowing every $3^j$ that fits the current window. Charge at most $(t+1)/(t-1)$ for that vertex and its descendants, with $t$ at least 402 and at least the current floor. All remaining future paths start at Mersenne roots or continue from open primes through vertices 1 modulo 3. At the lower comparison use just the selected simple factors; at the upper comparison allow $(1+3^{-19})(1+2^{-16})$ for the ternary component, the binary component and restoration. All four cases close in 603, 34, 87 and 26 nodes respectively. A separate enumeration with shorter windows, base-2 Fermat tests and reversed branch order closes in 753, 45, 109 and 36 nodes. [Search and path allowances](four_bad_primes.py), [previous finite enumeration](four_bad_primes.md)

Finally, if all the primes 2 modulo 3 are among the primes through 401, each is simple and all remaining odd components contribute zero at 3. Enumerate the primes $q\le401$ with $9\mid q+1$ compatible with $C$ and 17. Their list with charges $v_3(q+1)$ is $(17,2),(53,3),(71,2),(107,3)$. Above the baseline one unit per prime, the total extra is at most six. Even ten small primes together with the binary charge therefore supply at most $10+6+2=18$, below $e\ge19$. This covers the case of nine small primes and proves the extra assertion for ten. The analytic marking estimate and the finite classification have written proofs with arithmetic certificates. The Lean results cover the seed closure and the simultaneous binary obstruction.

## Eleven primes when the other repeated bases have smaller reciprocal sum

If $H\le2^{-72}$, then **at least eleven distinct odd prime divisors of $n$ are 2 modulo 3**. This includes the entire family where 3 is the only repeated odd prime and $e$ is any odd multiple of 19.

First $a\ge68$. For $1\le a\le67$ all prime factors of $2^a+1$ and of the ternary seed $3^{19}+1$ are smaller than $2^{72}$. A recursive factorization of their successors with the required prime 17 either uses a simple prime twice or spends more than $a+1$ powers of 2. The exact small-exponent check uses a primitive-root primality certificate for every supplied prime factor. Thus the binary factor together with the marking cost is less than $1+2^{-64}$.

Suppose there are exactly ten primes of residue 2. Eight or nine lie through 401. If there are eight and either remaining prime repeats, the surviving graph has at most one more simple bad vertex, already excluded by the four one-place searches above. If there are nine small and the remaining prime repeats, the surviving graph contains no further bad vertices. Enumerating all three-element additions to the fixed six leaves 29 possible small sets after the prefix graph test. For each, replay the search with zero further bad vertices. Allow the exact ternary factor at $e=19$, or the interval $[1,1+3^{-57}]$ at $e\ge57$, and binary and restoration cost $1+2^{-48}$. All 58 searches close.

For the remaining cases all ten bad primes are simple, so their successor valuations and the binary charge must sum exactly to $e$. If $e=19$, let $w$ be the sum of the charges of the eight or nine small primes and write down the one or two charges of the large bad primes in nondecreasing order. They are positive integers of sum between $19-w-2$ and $19-w$. At a window the search permits only these charges, removes one copy of the selected charge, and allows for a path starting at $p\ge 2\cdot3^j-1$ for each remaining charge $j$. A genuinely simple prime removed by marking can leave a place vacant. The search permits this, since its lower comparison uses only already selected factors. All 123 charge profiles close after 588,808 nodes in total.

If $e\ge57$ and there are eight small primes, their charge satisfies $w\le13$ on the four surviving pairs. At least one of the other two primes therefore has charge $j\ge21$. With nine small primes, their charge is at most $9+6=15$, so the single remaining prime has $j\ge40$. Delete this large prime and all its descendants from the simple graph. There is at most one next vertex at each step, so the loss over the entire path is at most $(p+1)/(p-1)$, where $p\ge2\cdot3^j-1$. Each required small vertex and every member of the ternary core precedes this cutoff. If the prime was previously marked, its descendants have already been paid for. After multiplying by the binary and marking factors the total allowance is less than $1+2^{-16}$ in the first case and $1+2^{-48}$ in the second. The four one-place searches and the 29 zero-place searches for $e\ge57$ therefore apply. This excludes ten primes in every case. [Certificate and exact allowances](nineteen_prime_count.py)

A second replay used windows of ratio approximately $3/2$, base-2 and base-5 compositeness witnesses, recursive generation of the odd-part products, and the opposite branch order. It checked all 123 charge profiles in 745,071 nodes and all 58 searches with no further bad vertex in 18,683 nodes. The primary zero-place total was 14,384. These totals measure finite arithmetic replays; the complete eleven-prime theorem has a written proof.
