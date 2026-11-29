# Classifying small external supply with unrestricted raised primes

**Among unitary perfect numbers with a raised prime, the complete list for total external supply $D\le125$ is $90$ at $D=3$ and $146361946186458562560000$ at $D=125$. Whenever $D$ is a squarefree product of Mersenne primes, with no upper bound on $D$, only $90$ occurs.** Both statements allow arbitrary binary exponents, raised bases and multiplicities. For $90$ the raised component $9$ supplies the simple component $5$, and the binary successor supplies $D=3$. [Definition and computation of external supply](external_supply.md)

## Enumerating the odd part of the cut

Let $m$ be the product in all raised trees and $u=n/m$, with $I$ the bit length of $D$. They are coprime and satisfy
$$
 \sigma^*(m)/m=2^I/D,\qquad \sigma^*(u)/u=D/2^{I-1}.
$$
Every prime dividing $D$ is raised and has exponent at least two in $m$. To enumerate $m$, sort its full prime powers. At a prefix write $N$ for the product, $E$ for the product of the successors and $w=v_2(E)$. There are at most $s=I-w$ remaining components. Put $A=2^I N$, $b=DE$ and $g=A-b$. A nonempty completion requires $g>0$. The next component $x$ satisfies $x+1\le sA/g$ by the reciprocal loss bound. A last component is exactly $b/g$. With two remaining, their values $x<y$ satisfy $(gx-b)(gy-b)=Ab$ and $0<gx-b<\sqrt{Ab}$. [Prefix bound](external_supply.md)

Every odd prime already demanded by $DE$ must appear to at least its demanded exponent. If it has already been selected, an excessive demand ends the branch. If the number of demanded bases still missing equals $s$, the next component is a power of one of those bases. In all other cases one can test every odd value up to the bound or use the two-factor identity. The final check tests the entire successor identity. This enumerates 13 candidates for $m$ over $3\le D\le63$ odd. The only supplies with any candidates are $3,7,13,15,25,27,45$. The largest value of $m/\operatorname{rad}(m)$ on these candidates is 4725. Since all raised components occur in $m$, their excess product $C$ divides $m/\operatorname{rad}(m)$. The finite search at $a<16$ with $C\le4725$ takes 1,408 states and gives only $90$ with nonempty raised support. [Finite-exponent search](excess_product.py)

## Enumerating the complement for every larger binary exponent

The odd components in $u$ have inverse abundancy product $2^{I-1}(1+2^{-a})/D$. They belong to the complementary seed trees. Their successors use only simple nonseeds in those trees and a total raised reserve dividing $D$. None of the components has a prime factor in common with $m$. For a sorted prefix with product $N$, successor product $E$ and $w=v_2(E)$, let $F$ be its simple components still available as targets and let $d$ be its unspent reserve, initially $D$.

Put $h=2^{I-1}$ and $g=DN-hE$. One must have $g>0$. If the prefix is complete, $a=I+w-1$ and $2^a=hE/g$. For any proper extension $2^a>hE/g$ and $a\ge I+w$. With $a\ge16$ this gives a lower bound $T$ on $2^a$ by taking the largest of $2^{16}$, $2^{I+w}$ and the least power of two strictly exceeding $\lfloor hE/g\rfloor$.

If the next component is $x$, paths crossing from the prefix lose at most $2|F|/x$ in inverse product. Paths starting at Mersenne leaves lose at most $4/x$ in total. Every other new leaf consumes at least one occurrence from $d$ and the corresponding paths lose at most $2\Omega(d)/x$. Thus the next value satisfies
$$
               x\le\frac{TDN(2|F|+2\Omega(d)+4)}{TDN-(T+1)hE}.
$$
For a successor $x+1$ enumerate powers of two times a divisor of $d$ times a subset product from $F$. Test its coprimality to both $N$ and $m$. Any prime power in a seed can enter here. Only a possible simple prime becomes available as a future target. [Path partition and reciprocal estimates](exterior_gap.md)

For $D\le63$ the core search visits 75,715 states. All 13 complementary searches at $a\ge16$ close with zero hits, over 52,386 states together. A separate direct scan without the two-factor shortcut gives the identical 13 cores. These are exact arithmetic checks with Python assertions enabled and GNU factor on PATH. [Reproducible checker](small_external_supply.py)

## Completing the range through 125

A cut can be excluded on either side. The odd core must contain each prime of $D$. Therefore the entire complement avoids these primes even before any core is specified. In the preceding complement calculation, forbid just the prime factors of $D$ and lower the minimum binary exponent to one. For $65\le D\le123$ odd this exhausts all complements except for $D=65,75,81,91,95,99$, where we use the odd-core search instead. These six supplies have zero possible cores in 30,918 states together. For the other supplies the complete complement searches give zero hits in 576,931 states.

For $D=125$, run the complement search first forbidding $5,3$ and then forbidding $5,7$. They close in 11 and 58 states respectively. Hence three and seven both divide the complement $u$. They divide neither $m$ nor any successor $x+1$ in $m$, since the odd part of $\sigma^*(m)$ equals $m/D$. The odd-core search with these exclusions visits 91,218 states and returns exactly
$$
                 m=5^4\cdot79\cdot157\cdot313 .
$$
Since $C\mid m/\operatorname{rad}(m)=125$, the unrestricted classification for $C\le125$ now applies. Of those five numbers, only two have any raised primes. Direct calculation of external supply on those two gives $3$ and $125$ respectively. [Earlier excess classification](exterior_gap.md) [Complete arithmetic replay](small_external_supply.py)

## Replacing the raised trees

Suppose $D=\prod_j(2^{k_j}-1)$ is a squarefree product of Mersenne primes, so the $k_j\ge2$ are distinct. Its unitary divisor sum is $2^{\sum_j k_j}$. Moreover
$$
 \frac{D}{2^{\sum_j k_j}}=\prod_j(1-2^{-k_j})\ge1-\sum_j2^{-k_j}>1/2.
$$
The last inequality uses the strict upper bound $1/2$ for each finite subsum of $\sum_{k\ge2}2^{-k}$. Therefore $I=\sum_j k_j$ and $D$ and $m$ have equal unitary abundancy. Since all primes of $D$ are raised, $D$ is coprime to $u$. Replacing $m$ by $D$ gives another unitary perfect number $uD$ with the same binary exponent. Every surviving component of $u$ is unraised with its original exponent. All components introduced by $D$ are simple. Hence $uD$ has empty raised support and equals $6,60$ or $87360$. The only Mersenne primes in their factorizations are three and seven. This leaves $D=3,7,21$, all in the completed range. [Empty-support classification](squarefree_quotient.md)

Lean checks the replacement step directly for the original unitary-perfect predicate, with coprimality and equality of the two unitary abundancies as its hypotheses. Its axiom audit reports propositional extensionality, classical choice and quotient soundness. [Lean replacement theorem](replace_unitary_factor.lean)

The same replacement applies to any nonempty subset $S$ of raised roots whose trees supply no raised prime outside $S$, provided $D_S$ is a squarefree product of Mersenne primes. The numerator of this cut is again $2^{I_T}$, and the replacement removes precisely the raised bases in $S$. Its hypotheses concern the selected trees only. [General cut identity](external_supply.md)

To reproduce the classification, run from the repository root.

~~~sh
python3 research/Erdos1052/small_external_supply.py
~~~

Saevarl with Codex (gpt-6.2-astra). The computation and the reduction to the empty-support case concern the stated families. The full finiteness conjecture remains open.
