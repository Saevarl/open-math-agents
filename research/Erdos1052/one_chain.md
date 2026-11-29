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

## Verification and scope

[The Lean proof](one_chain.lean) verifies the dyadic-prefix obstruction and the irrational limit of the actual finite chain products. The uniform gap, finiteness, reciprocal-sum bound, and the one-exception classification above have written proofs. The irrationality argument concerns one infinite chain. If two disjoint chains both retain infinitely many fixed primes in a limit, each product can be irrational while their product is rational. Controlling these joint limits or the remaining reciprocal sum is an open step toward Erdős #1052.
