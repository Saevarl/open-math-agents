# Five distinct primes in the odd quotient

For a unitary perfect number $n=2^a m$ with $m$ odd, let $Q=m/(2^a+1)$. **The only examples with $\omega(Q)\le5$ are $6,60,90,87360$.** Their respective quotients are $1,3,15,21$. In particular, none has exactly five distinct residual prime bases.

For $a\ge17$ and any four distinct odd primes, the sum $H$ of reciprocals of the primes dividing $Q$ outside those four exceeds $2^{-23}$. This estimate allows the number of other primes and all their multiplicities to vary.

## Reducing the reciprocal estimate to a finite check

Suppose $H\le2^{-23}$. Deleting three of the four primes separately shows that each must divide $Q$ and must have reciprocal greater than $2^{-15}-H$. Thus all four are below 33000. [Previous deletion estimate](four_residual_bases.md)

For a prefix $J$ of the sorted quadruple keep the components at its bases and each other seed component whose successor has odd part supported on $J$. Here the seeds are the prime divisors of $2^a+1$, the successor of a component $x$ is $x+1$, and its inverse abundancy factor is $x/(x+1)$. Let $P_0$ be the product of the kept factors. Write $P=(1+2^{-a})/2$ for the product over all odd components. If all $k$ further reserved primes are at least $b>257$, the reciprocal sum outside $J$ is at most $H'=H+k/b$; for full quadruples take $H'=H$. In each case $H'<1/4$. The omitted nonseed factors have total loss at most $H'$, and the omitted seed factors have loss at most
$$
\frac34\left(\prod_{p\in J}\frac p{p-1}\right)\frac{H'}{1-H'}<3H'
$$
when $H'>0$. This follows by summing over distinct successors with binary part 2 or 4, using the four least odd primes for the product bound. With zero reciprocal sum the loss is zero. Consequently $P_0\ge P>1/2$ and $P\ge P_0-4H'$.

For a full quadruple, the checker proves $P_0>1/2+2^{-17}$. It may cover an entire group of quadruples by proving the stronger inequality with $4k/b$ added to the threshold on the common prefix. In both cases $P>1/2+2^{-17}-4H>(1+2^{-17})/2$, which contradicts $a\ge17$.

The first pass uses the previous subset and reciprocal-tail bounds with the new threshold. It visits 54 singleton prefixes, 1,431 pairs, 24,921 triples and 323,974 full quadruples. It leaves 359 quadruples for the following second pass. [First-pass algorithm](four_residual_bases.py)

## Using the exact binary order

The second pass only uses full quadruples, so every prime of $Q$ outside the quadruple is at least $2^{23}$. For each reserved $p$, examine each exponent with $p^e\le4096$ for which $p^e+1$ has odd part supported on the quadruple. Combine all larger exponents into one case, using the least power of $p$ above 4096 for the inverse-factor lower bound. For every specified exponent subtract the odd factors of its actual successor from the appropriate exponent budgets.

Let $s=1+v_2(a)$. If an odd prime $b$ divides the binary successor, $v_2(\operatorname{ord}_b(2))=s$. Conversely, when the order is exactly $2^s$, the prime necessarily divides $2^a+1$. Indeed $2^{2^{s-1}}$ is a nontrivial square root of one modulo $b$, hence equals $-1$, and $a/2^{s-1}$ is odd. If such a $b$ is a reserved base, it also divides $Q$. Therefore its exponent in $n$ is at least two, and at least one occurrence is already supplied by the binary row. Charge that occurrence and reject a specified exponent of one. [Lean forced-seed lemma](residual_seed_order.lean)

The compatible seed successors through 32768 are tested against the exact order level, the remaining budgets, and distinctness of component bases. For each candidate $b$, the checker obtains the order level by raising 2 to the odd part of $b-1$ modulo $b$ and repeatedly squaring to one. A separate modular exponentiation tests whether the full order is a power of two. Only levels present in the candidates, level one for the pure seed 3, and an unrestricted fallback for every other level are needed. The fallback allows the other levels without charging any unlisted compulsory seed.

The upper reciprocal tail is evaluated with the *remaining* finite prime exponents in the geometric sums, using an infinite sum for each unspecified exponent. The checker subtracts all enumerated terms compatible with these budgets before applying the tail bound. The product search uses directed integer rounding as in the preceding certificate. All 359 remaining quadruples pass. [Full certificate](five_residual_bases.py)

## Exhausting the possible prime powers

If $a\ge17$ and $\omega(Q)\le5$, there must be five residual bases. In increasing order the first two are less than 4096, the third less than 12288, the fourth less than 65536, and the fifth less than $2^{23}$. These follow by deleting respectively one, two, three and four of the least bases and bounding the reciprocal sums of the rest. The binary weights of all nonseeds therefore sum to at most $12+12+13+16+23=76$. Each seed contributes at most two, so
$$
a+1\le2\omega(2^a+1)+76\le86+(a+1)/2.
$$
In particular $a\le171$. Smaller $a<17$ are automatically within range.

For every $1\le a\le171$, verify the binary factorization and its primality certificates. For $a\ge17$ use the actual number of binary factors, counted without multiplicity, in the first inequality to discard impossible exponents. The largest surviving exponent is 90. Select up to five seed exponents to leave open, with all other seed components fixed. Complete the remaining odd components in increasing order, imposing the exact product identity and binary weight. [Component bound](residual_completion.lean) [Binary factor certificates](binary_seeds_195.json)

To accelerate this search, keep the prime powers already forced by the binary row and the selected odd successors. A prime forced to an exponent exceeding its already selected component rules out the branch. If there are more unassigned forced bases than remaining components, the branch is also impossible. Whenever the counts agree, a new component can only be a power of a forced base and must attain its forced exponent. Trial division of a successor may omit factors; any unresolved cofactor is left out of the lower bounds. The last component follows from exact division. Every survivor is tested against the original integer identity.

The enumeration visits 21,340 nodes and produces the four values above. As a cross-check, the earlier unrestricted component enumerator found the same four values through $a=18$ from 5,301 integer completions before the prime-power checks. This is a classification by support of the odd quotient; the original conjecture includes unbounded support sizes. [Enumeration and certificate](five_residual_bases.py)
