# A repeated-prime bound when at most four odd primes are 2 modulo 3

Let $n$ be unitary perfect with $v_2(n)\ge256$. Suppose at most four of its distinct odd prime divisors are congruent to 2 modulo 3, counting bases of every multiplicity. Then
$$
 \sum_{\substack{p>3,\ p^2\mid n\\p\ \mathrm{prime}}}\frac1p>2^{-160}.
$$
This allows arbitrarily many repeated primes and arbitrarily large exponents. The earlier exceptional-prime bound counts simple primes $2\bmod3$ as well; the sum here contains only genuinely repeated bases outside 3. [Earlier bound](exceptional_mass.md), [arithmetic certificate](four_prime_mass.py)

Write $H$ for the displayed sum, assume $H\le2^{-160}$, and let $a=v_2(n)$ and $e=v_3(n)$. All primes above 3 through $2^{160}-1$ are simple if present. If $e\le1$, the full repeated-base gap $H>2^{-39}$ at $a\ge38$ already applies. The cases $e=2,3,4$ follow from the stronger previous inequalities outside 3. [Repeated-base gap](divisor_paths.md), [three small ternary exponents](exceptional_mass.md#the-exponents-2-3-and-4-at-3)

For $e\ge5$ the first three simple bad primes (those $2\bmod3$) are $5,q,r$ with $q\in\{11,17,23\}$ and $r\le401$; 7 is also simple. Remove the repeated primes other than 3, all simple vertices whose successor sums they divide, and the descendants of those vertices. The remaining graph is closed under simple parents. Its removed factors cost at most $(1-7H)^{-1}$. In particular
$$
  (1+2^{-a})(1-7H)^{-1}<1+2^{-128}.
$$
Every prime forced by $2^{27}+1$ through recursive successor factorization lies below $2^{160}$. The repeated use of a prime above 3 in this closure still gives a contradiction, so $v_3(2^a+1)\le3$. [Marking and rank estimates](three_smooth_sources.md), [checked seed closure](four_bad_primes.py)

If $e\ge64$, the stable fourth-prime theorem puts four distinct simple bad primes through $2^{64}$. These exhaust all bad primes by hypothesis. Every repeated prime other than 3 is therefore 1 modulo 3, and its successor contributes no factor of 3. The four simple primes and the binary seed give $e\le3+1+2+5+40=51$, a contradiction. [Stable fourth-prime theorem](three_bad_primes.md#an-absolute-cutoff-for-the-fourth-prime)

It remains to consider $5\le e\le63$. The factors of $3^e+1$ and all their forced simple ancestors are below $2^{160}$, since $3^{63}+2<2^{160}$ and every further parent is smaller. Explicitly factor this seed, adjoin 5 and 7, and recursively factor the successors. Discard a repeated use of any prime above 3 or the occurrence of five bad primes. Only $e=5,7,11,13$ survive. The computation uses recursive prime certificates and checks every factor product.

At $e=11$ or 13, the ternary seed together with 5 forces three bad simple primes. If the remaining bad prime is simple then all repeated primes have residue 1 modulo 3, and the same $3^4$ or $3^6$ divisibility condition on its successor as in the four-prime classification holds. If the remaining prime repeats, or no fourth occurs, the surviving graph has no further bad vertex. Thus in every case the graph obeys the same forbidden residue list. Its upper bounds 1.772 and 1.891 leave more than the required factor $(1-7H)^{-1}$. [Four-prime bounds](four_bad_primes.md#bounding-the-ternary-exponent)

At $e=7$ the stable smaller cutoff forces a fourth simple prime among $11,17,29,41,47$ in addition to $5,23,137$. Again all repeated primes have residue 1 modulo 3, so the ternary valuation determines the same seed restrictions. Use the four compatible finite searches at binary allowance $1+2^{-128}$, now also paying for the removed components. Their lower-bound prunes remain valid since all omitted factors are at least 1.

At $e=5$ the three required simple bad primes spend $w\ge3$ units of valuation. If $w>5$ the balance is impossible. At most one further simple bad vertex survives. If it exists, its charge is between 1 and $5-w$, even if some ternary valuation was spent on removed components. For $w=3$ the earlier searches permit charges 1 and 2; for $w=4$ they permit charge 1. Each such search also permits the extra vertex to be absent. For $w=5$ run the zero-charge search: the twelve additional cases close in 218 nodes. Every comparison again uses the binary allowance that covers the restoration cost. This proves the strict bound.

The mass bound is a written proof using the linked finite certificates. It does not yet have a full Lean replay. No uniform upper bound for the binary exponent in the original conjecture follows from this inequality alone.
