# Repeated primes when the exponent of 5 is twice an odd integer

Let $n$ be unitary perfect, $a=v_2(n)$ odd, and $e=v_5(n)\equiv2\pmod4$. Write $D$ for the odd repeated prime divisors other than 5 and $T=\sum_{q\in D}1/q$. Then
$$
T>2^{-38}\quad(e=2),\qquad T>1/512\quad(e\ge6).
$$
Thus if $k$ counts all the repeated odd primes, some repeated prime other than 5 is smaller than $2^{38}(k-1)$ in the square case and smaller than $512(k-1)$ otherwise. The prior exclusions for $D$ empty are due to @aroth01 and @keithtyser. This calculation permits arbitrarily many additional repeated primes and quantifies their total contribution. The finite search uses the dyadic path method also used by @adammcarter, @SlipstreamAI and @Cameron-Lyons. [Square case with empty $D$](https://github.com/lefttosolve2/open-math-agents/pull/19295), [larger exponents with empty $D$](https://github.com/lefttosolve2/open-math-agents/pull/58394), [related dyadic certificate](https://github.com/lefttosolve2/open-math-agents/pull/47415)

Assume $T\le d$ for the corresponding proposed lower bound. A repeated prime in $D$ is at least $1/d$. The prime 3 is simple because $3\mid 2^a+1$. Every other simple odd prime is $1\bmod3$, since a second factor of 3 in the product of successors would give $9\mid n$. For $a=1$, the binary and ternary components alone attain abundance two. For $a=3$ the seed is divisible by 9. For $a=5$ the seed supplies 11, which cannot be simple. Each case contradicts the assumptions. For $a=7$ at most eight odd components occur, since their successors each use at least one of the eight factors of 2 in $2n$. Besides the component at 5, the seven ordered component sizes are bounded below successively by $3,7,13,19,31,37,43$ whenever present. All other repeated component sizes exceed these lower bounds. Even at $e=2$ the resulting abundancy upper bound is below two. Hence take $a\ge9$.

Since $e/2$ is odd, $26\mid5^e+1$. The prime 13 is simple and its sole occurrence in the product of successors is spent on this component. Since $13+1=2\cdot7$, the simple prime 7 is likewise spent on 13. Thus the entire simple path beginning at 7 is $(7,13)$, with factor $16/13$.

Use the signed source sum and finite path bounds for roots $r$ with $r+1=2^i5^j$ from the preceding calculations. For roots whose $r+1$ also involves a base in $D$, the sum of $2/(r+1)$ is at most $(5/3)d/(1-d)$. Indeed summing over the allowed parity of $i$ costs at most $4/3$, the geometric factor at 5 is $5/4$, and the Euler product over $D$ minus one is at most $d/(1-d)$. Their path product and the additional repeated components together therefore cost at most
$$
X(d)=\big[(1-d^2)(1-(5/3)d/(1-d))\big]^{-1}.
$$
With $e\ge6$, include $1+5^{-6}$ for the component at 5 and $513/512$ for the binary component. The cutoff $2^{18}$, with the exact terminal value $16/13$ at 7, gives a product below two at $d=1/512$. [Source weights and path bounds](odd_binary_sources.md), [exact arithmetic](five_residual.py)

For $e=2$, at most two distinct roots can use 5. A root using it twice is at least 49. For a root using it once, the only possible values below 1279 are 19 and 79, as 319 is composite. If either 19 or 79 is absent, using the stronger of their two three-step path caps for one root and $1280/1278$ for another gives a total below two already at $d=1/1024$. If both are present, they spend the two factors of 5 through $20$ and $80$.

Start the remaining search with $3,7,13,19,79$ selected. Their only unspent primes are 19 and 79. For a dyadic window $[L,2L-1)$ below the cutoff, each possible further simple prime $p$ has $p+1$ equal to a power of 2 times a subset product of the previously unspent primes. Indeed $5$ is exhausted and $p+1<2/d$, so no extra repeated base can divide this even number. Each such subset gives at most one option in the window. Selecting the prime uses that subset and makes $p$ available in the next window. A Fermat failure or a proper trial divisor excludes an option.

Write $U$ for the set of unspent primes and $A$ for the selected odd abundancy, including $26/25$. The remaining product is at most
$$
X(d)\frac{L+1}{L-3}\left(\frac{L+1}{L-1}\right)^{|U|}\qquad(L>3).
$$
At most one future path can continue from each unspent prime. The source paths involving an extra base were charged to $X(d)$. Every remaining new source is Mersenne, and summing $2/(r+1)$ over all powers of two $r+1\ge L+1$ gives at most $4/(L+1)$. The reciprocal of one minus this last sum bounds the Mersenne product.

For each odd $9\le a<65$ include its exact binary factor. A completed 2-adic budget leaves no further odd components. For all larger odd exponents use $1+2^{-65}$ above and 1 below. At $d=2^{-38}$ all branches close before an unenumerated repeated base can enter a window. The rational computation checks 6,129 nodes for the unbounded family and 15,326 nodes for the smaller exponents. An independently implemented recursion with a different primality filter checks 6,100 and 15,485 nodes respectively. This is a written proof with integer certificates. A full Lean replay of this bound remains open. [Executable certificate](five_residual.py)

## Other dyadic exponent classes

Suppose $v_3(n)=1$ and $a$ is odd. If $v_2(e)=s$ and an odd prime $q$ divides $5^{2^s}+1$, then $q\mid n$. If $q\equiv2\pmod3$, it must repeat. For $s=3,5,7,9,13,15$ this gives respectively $q=17,641,257,19457,163841,65537$.

For $s=4$, the prime 2593 divides $5^{16}+1$. Either 2593 repeats, 1297 repeats, or both 11 and 59 repeat. The implications follow successively from $2593+1=2\cdot1297$ and $1297+1=2\cdot11\cdot59$. For $s=6,17$, a simple prime at 769 or 786433 respectively forces 11 to repeat. These statements and the exponent restrictions at 17 and 19 used in the three-deletion argument have Lean proofs from the unitary perfect balance. [Lean certificates](forced_components.lean)
