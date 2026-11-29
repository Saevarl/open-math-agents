# One prime chain in a unitary perfect number

Write an odd prime-power component of an integer as $Q=p^e$, where $p^e$ exactly divides it. Its contribution to the unitary abundancy is $1+1/Q$. A chain here consists of simple odd prime components $p_0,\ldots,p_j$ such that

$$
p_{i+1}+1=2^{k_i}p_i,\qquad k_i\ge1.
$$

**Theorem.** Fix a nonnegative integer $h$. There exists $\delta_h>0$ such that the product $P$ of the odd-component abundancy factors of one finite chain and at most $h$ further odd prime-power components satisfies $|P-2|\ge\delta_h$. The chain may be empty. The number of primes in it, the gaps $k_i$, and the values of all the further components can vary.

Consequently only finitely many unitary perfect numbers have all their odd components in one chain and at most $h$ exceptions. Moreover, there are $a_h$ and $c_h>0$ such that, in *every* unitary perfect number with binary exponent $a\ge a_h$, removing any such chain and any $h$ additional components leaves components satisfying

$$
\sum_{Q\ \mathrm{remaining}}\frac1Q\ge c_h .
$$

## The limit of an infinite chain

Put $S_0=0$, $S_{i+1}=S_i+k_i$, $x_i=p_i/2^{S_i}$ and $y_i=(p_i-1)/2^{S_i}$. Direct multiplication gives

$$
\prod_{i=0}^{j}(1+1/p_i)=\frac{p_0+1}{x_j}.
$$

The $x_i$ decrease strictly, the $y_i$ increase weakly, and $x_i-y_i=2^{-S_i}$. An infinite chain has a limit $R\ge p_0-1>0$ with $y_i\le R<x_i$ for all $i$. Hence $F_t=\lfloor2^t R\rfloor+1$ equals $p_i$ at $t=S_i$. At an intermediate position $t=S_i+u$, $0<u<k_i$, the bounds at $i+1$ give

$$
2^u p_i-2^{1+u-k_i}\le 2^t R<2^u p_i-2^{u-k_i},
$$

so $F_t=2^u p_i$ is even. Thus each odd $F_t$ is prime.

Suppose $R=m/d$ for positive integers $m,d$. Write $d=2^v b$ with $b$ odd. Choose $s=S_i\ge v+1$, and put $p=p_i$. For every positive multiple $j$ of $\varphi(bp)$, Euler's theorem gives

$$
2^{s+j}m\equiv 2^s m\pmod{2dp}.
$$

Indeed the difference is divisible by $bp$ and by $2^{v+1}$, which are coprime. Dividing by $d$ and taking floors gives $F_{s+j}\equiv F_s=p\pmod{2p}$. For large $j$ this is an odd multiple of $p$ larger than $p$. This contradiction proves $R$ irrational, so the limiting chain product $(p_0+1)/R$ is irrational as well.

## Separation from 2

Suppose a sequence of the allowed finite products tends to 2. Order the exceptions in each product and pad their list of factors with ones to length $h$. Pass to a subsequence on which each slot either stabilizes or its component tends to infinity. Their product tends to a positive rational $C$, itself a finite product of odd-component factors.

Starting at the first chain prime, take successive subsequences. Each next position either terminates the chain, tends to infinity, or stabilizes at a prime. The total product of any finite tail starting at $q$ is at most $(q+1)/(q-1)$, by the telescoping identity and $x_j\ge q-1$ when the tail is indexed from $q$. If the first position that fails to stabilize terminates the chain or escapes to infinity, the limiting product is $C$ times a finite prime-chain product. A product of zero or one odd-component factors is at most $4/3$. With two or more factors its numerator before reduction is divisible by 4 and its denominator is odd, making equality to 2 impossible.

If every position stabilizes, take a diagonal subsequence. Beyond $L$ fixed positions, every tail starts at $q\ge 1+2^L(p_0-1)$, since $p_{i+1}-1\ge2(p_i-1)$. The uniform tail bound shows that the products tend to $C$ times the infinite chain product. This limit is irrational and therefore cannot be 2. Both cases contradict the assumed sequence, proving the asserted uniform gap.

For a unitary perfect number $2^a m$ with $m$ odd, the odd product equals $2/(1+2^{-a})$. Hence the gap bounds $a$ whenever all of $m$ is covered. Finiteness for each fixed $a$ is Theorem 3 of [Subbarao and Warren](https://doi.org/10.4153/CMB-1966-018-4).

For the assertion about the remaining components, shrink $\delta_h$ to at most $1/2$ and take $a_h$ large enough that the full odd product is at least $2-\delta_h/2$. The product of the removed factors is below 2 and at most $2-\delta_h$. Taking logarithms of the quotient and using $\log(1+1/Q)\le1/Q$ gives $c_h=\log((2-\delta_h/2)/(2-\delta_h))>0$.

## The case of one exception

The unitary perfect numbers with at most one odd component outside one chain are exactly **6, 60 and 90**.

For squarefree odd part, [Graham's theorem](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf) gives $6,60,87360$. In $87360$, the only permitted edges among $3,5,7,13$ are $3\to5$ and $7\to13$, so at least two components lie outside any one chain.

For nonsquarefree odd part, the exception is a proper odd prime power $Q\ge9$. Every chain has product at most $16/9$. Indeed, a starting prime at least 5 gives the bound $6/4$. If the chain starts at 3, its singleton product is $4/3$. A first gap $k_0\ge2$ gives $y_1\ge5/2$. For $k_0=1$ the next prime is 5, with $x_1=5/2$. Any continuation must have $k_1\ge2$, since $2\cdot5-1=9$ is composite, and then $y_2=5/2-2^{-k_1}\ge9/4$. The telescope gives the bound in all cases, including the empty chain.

Thus the entire odd product is at most $160/81<256/129$, forcing $a\le6$. Theorem 1 of [Subbarao, Cook, Newberry and Weber](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Cook_Newberry_Weber1972.pdf) lists all possibilities for these binary exponents. Only 90 has nonsquarefree odd part. The three claimed numbers qualify using the chain $3$, the chain $3,5$, and the singleton $5$ together with $3^2$, respectively.

## Effective enumeration

For a finite chain, its terminal value $x=p_j/2^{S_j}$ has a stronger restriction than $p_0-1<x\le p_0$. For every integer $t\ge0$, the ceiling $\lceil2^t x\rceil$ is even or prime. At an endpoint bit $S_i$ it is $p_i$. Between endpoint bits the inequalities used above apply with a strict lower bound and a weak upper bound, since $y_i<x\le x_i$ for every prefix of a finite chain. Beyond $S_j$ the ceiling is an even multiple of the terminal prime.

For *every* positive rational $R$, some upper prefix $z=\lfloor2^tR\rfloor+1$ is odd and composite. To see this, first find arbitrarily late odd prefixes. If all later prefixes are even, the recurrence for floors forces $F_{s+j}=2^jF_s$ for every $j$ after that point. Dividing by $2^j$ and taking the limit gives $2^sR=F_s$, contrary to $F_s>2^sR$. Apply the earlier modular recurrence to an odd $F_s>1$ beyond the power of 2 in the denominator. A later odd multiple of $F_s$ larger than $F_s$ supplies the composite. A search over $t$ therefore terminates. The interval $(R,z/2^t]$ contains no terminal value of any finite chain.

This produces an algorithm for listing every unitary perfect number for each given $h$. Include the binary component $2^a$ among the additional factors to be selected, so the target for the complete product is exactly 2. Before choosing the chain root, order it and these at most $h+1$ components by their entire values. At a partial product $C<2$, if every remaining value is at least $B>1$, the entire product is at most

$$
C(1+1/B)^{h+1}(B+1)/(B-1).
$$

Choose $B$ large enough that this is below 2. The next value, whether a component or the root, has finitely many possibilities. A partial product equal to 2 can terminate immediately if all mandatory choices have been made. A partial product above 2 has no continuation. The empty-chain case uses just the component factors.

Once the root $r$ is fixed, let $C$ be the product of all selected additional factors, including the binary factor if already selected, and set $R=(r+1)C/2$. The completed normalized endpoint must be $x=R\prod(1+1/Q)$ over the remaining components. With no components left, test $x=R$ directly. In lowest terms the denominator must be $2^S$ and the numerator a prime. For $0\le t\le S$, the odd values of $\lceil2^t x\rceil$ reconstruct the entire candidate chain. Check its root, edges, distinct bases, and the exact abundancy equality.

If at least one component remains, then $x>R$. Find the forbidden interval $(R,z/2^t]$ just proved. If at most $b$ components remain, choose $B$ with $2^t R(1+1/B)^b\le z$. The smallest remaining component must be less than $B$. Recurse in increasing order, remembering which components are mandatory. Each step has finite branching and uses up one choice. This argument does not require an a priori bound on the binary exponent.

## Classification with two or three exceptions

For **either two or three** allowed exceptions, the full list is **6, 60, 90 and 87360**. At binary exponent below 8 this follows from the same Theorem 1 cited above. The additional example $87360$ qualifies with chain $3,5$ and exceptions $7,13$.

For $a\ge8$, the following reproducible exact computation excludes all candidates. With at most three odd exceptions their product is at most $C_3=(4/3)(6/5)(8/7)=64/35$, since their bases are distinct odd primes. The required odd product is at least $T=512/257>C_3$, so the chain is nonempty. Its product is at most $(r+1)/(r-1)$, giving $r\le(T+C_3)/(T-C_3)=537/23$. For two exceptions the same calculation gives $r\le577/63$.

[The search](one_chain_search.py) starts at these finitely many prime roots and applies the interval rule to the remaining factors in increasing order. When $R<r-1$, it uses $r-1$ itself as the upper forbidden endpoint. When $R\ge r$, no further component can be added. When the last remaining factor is an odd power $Q$, the dyadic denominator of the final endpoint forces $Q$ to divide the current reduced numerator, since $Q$ is odd and coprime to $Q+1$. All primality tests use exact trial division. The relaxed terminal test only asks for $r-1<x\le r$, a dyadic denominator and a prime numerator. After the interval pruning, no candidate meets these terminal requirements.

| Maximum odd exceptions | States visited for $a\ge8$ | Terminal candidates |
| --- | ---: | ---: |
| 1 | 7 | 0 |
| 2 | 376 | 0 |
| 3 | 183486 | 0 |

An additional replay selected the binary factor first for each exponent from 8 through 35. It visited 7,386 states. The five surviving dyadic fractions each have an odd composite ceiling at a bit position from 1 through 3, equal to 9 or 21. The increasing-order search above covers all binary exponents.

## Verification and scope

[The Lean proof](one_chain.lean) verifies the irrational limit of the chain products, the existence of a forbidden upper prefix for every positive rational, and the restriction on prefixes of finite endpoints. The uniform gap, finiteness, reciprocal-sum bound, the general enumeration algorithm, and the one-exception classification above have written proofs. The two- and three-exception classifications also use the exact Python search. The irrationality argument concerns one infinite chain. If two disjoint chains both retain infinitely many fixed primes in a limit, each product can be irrational while their product is rational. Controlling these joint limits or the remaining reciprocal sum is an open step toward Erdős #1052.
