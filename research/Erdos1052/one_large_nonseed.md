# One large prime outside the binary successor

**90 is the only unitary perfect number with exactly one repeated odd prime and at most one odd prime above 61 outside $B=2^{v_2(n)}+1$.** The repeated prime, its exponent and the binary exponent are unrestricted. Together with Graham's squarefree-odd-part classification, the examples with *at most* one repeated odd prime under the same condition are exactly $6,60,90,87360$. [Graham, 1989](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)

Write $a=v_2(n)\ge1$, $e=v_r(n)\ge2$, and call an odd prime dividing $B$ a seed. Let $Q$ be the unique nonseed above 61 when present, and set $w=v_2(Q+1)$, or $w=0$ when absent. A seed contributes at most two units to the binary valuation of $\sigma^*(n)$. For any odd $p$ the binary weight of $p^j+1$ is at most $v_2(p+1)$, with equality at odd $j$ and weight one at even $j$. The small odd primes together contribute at most $\sum_{2<p\le61}v_2(p+1)=33$. The large seeds exceed 64 and their product divides $B<2^{a+1}$, so their number is at most $a/6$ (their product is at least $2^{6k}+1$ for $k>0$, hence $2^{6k}\le2^a$). Thus

$$
a+1\le 33+a/3+w.
$$

If $Q$ exists and $Q\nmid r^e+1$, it must be supplied by a simple seed: its only other possible odd suppliers are simple nonseeds at most 61, whose successors cannot reach $Q$. This argument includes $Q=r$. For $w\ge3$ the chain from a seed to $Q$ gives $2w\le a+1$ by the binary-return inequality. For $w\le2$, or for $Q$ absent, the displayed bound suffices. In all these cases $a\le195$. [Seed lemma](seed_primes.lean) [Path inequality](descent.lean)

## When the repeated prime is at most 61

If $Q$ is absent or $Q\nmid r^e+1$, then all odd factors of $r^e+1$ belong to the 16 other small primes, each simple. Indeed no odd row can supply a simple seed. Its binary part is at most 32, giving $r^e+1<2^{84}$ and $e<84$.

Otherwise $r^e+1=CQ$, where $C$ is twice or $2^{v_2(r+1)}$ times a squarefree divisor of the product of the 16 small primes other than $r$. Put $c=C+1<2^{84}$. Then $C(Q+1)=r^e+c$. If $e>v_r(c)$ this gives $v_r(Q+1)=v_r(c)<84$; otherwise $e<84$ already. Other contributions at $r$ are at most $\log_r B$ from the binary row, at most $2\log_r B$ from all simple seed successors since $\prod(s+1)\le B^2$, and at most $16\cdot 6$ from small nonseed successors. Consequently $e\le3a+200$.

For $e\ge2^{50}$ put $k=\lfloor\log_2 e\rfloor$. Apply Bugeaud's Theorem 2 to $r^{2e}-c^2$, taking $m=4$, $g=1$, bases $r^2,c^2$, exponents $e,1$, and $\mu=4$. Both bases are odd squares and are 1 modulo 4. The form is nonzero since $r^e=c$ would imply $CQ=C+2$, impossible for $Q>61$. The exponent 1 gives the required common-gcd condition. Take $\log A_1=2\log r<9$, $\log A_2=\max(\log4,2\log c)<168$. Then $b'\le e+1$, the maximum in the theorem is at most $k+3$, and $c_1(4)=66.8<67$. Converting $v_4$ to $v_2$ yields

$$
w\le v_2(r^e+c)\le v_2(r^{2e}-c^2)\le 210000(k+3)^2+1.
$$

Together with the two preceding bounds on $a,e$, this implies $e\le10^6(k+4)^2$. At $k=50$ this is below $2^{50}$, and each increment multiplies the polynomial by less than two. Hence $e<2^{50}$. [Bugeaud, *Linear forms in two m-adic logarithms*, Theorem 2](https://www.cambridge.org/core/journals/compositio-mathematica/article/linear-forms-in-two-madic-logarithms-and-applications-to-diophantine-problems/C29F69887B6E1FDAFA5557110BBA8433)

The checker proves $2^{96}\nmid r^e+c$ throughout this exponent range. At precision $j_0=v_2(r^2-1)$ the two power residues are $1,r$. At each $j\ge j_0$ the checker verifies $r^{2^{j-j_0+1}}\equiv 1+2^j\pmod{2^{j+1}}$. Thus exactly one of the two next exponent lifts matches each target. Of 1,703,936 base/cofactor pairs, 1,241,088 have a residue at precision 96. The least nonnegative exponent among them is 2,688,400,220,409,162,658,117 (base 47), greater than $2^{50}$. Hence $w\le95$, giving $a\le190$ in this case. In all cases for $r\le61$ it suffices to take $1\le a\le195$ and $2\le e\le3a+200$.

## The large repeated bases whose successors contain only small odd primes

Now take $r>61$. If $r$ is a nonseed, it is $Q$ and cannot divide its own successor. If $r$ is a seed and $Q$ is absent or does not divide $r^e+1$, the same conclusion holds about all odd prime factors of $r^e+1$: they are small and simple. The path bound above gives $a\le195$.

Write $P$ for the product of the 17 odd primes through 61. If $e$ is even, $r^e+1=2d$ with $d\mid P$. If $e$ is odd, the odd integer $(r^e+1)/(r+1)$ divides $P$. In either case $r^{e-1}<2P$. For each eligible $e$ and divisor $d\mid P$, the checker inverts the corresponding strictly increasing integer function on $r\ge67$, checks primality and verifies the entire successor. This leaves only $(r,e)=(73,2),(83,2),(191,2),(401,2),(2917,2)$.

## A large repeated seed supplying the exceptional prime

It remains to treat $r>61$ with $r\mid B$ and $r^e+1=CQ$. Here $C$ is 2 or 4 times a divisor of $P$. Put $c=C+1$. As before, either $r^e\le c$ or $v_r(Q+1)=v_r(c)$. Small nonseed successors cannot reach $r$. The binary row and all simple seed successors together contribute at most $B^3$ to its prime power. Hence

$$
r^e\le B^3 c\le B^3(4P+1),\qquad e\le 3a+200.
$$

Suppose $a>195$. The binary weight inequality implies $w\ge99$, so $Q\equiv3\pmod4$. An even $e$ would make $-1$ a square modulo $Q$, which is impossible. Hence $e\ge3$ is odd and $r+1\mid CQ$. If $Q\mid r+1$, then $r^{e-1}<2C\le8P$, forcing $r^2<8P$ and $Q\le r+1<2^{42}$, contrary to $w\ge99$. Therefore $r+1\mid C$. More precisely,

$$
r+1=2^v d,\qquad C=(r+1)d',\qquad v\in\{1,2\},\quad dd'\mid P.
$$

Indeed $r$ is a seed and the odd quotient $(r^e+1)/(r+1)$ leaves the entire binary part in $r+1$. Thus $r<4P<2^{80}$. Repeat Bugeaud's estimate above with $\log A_1=2\log r<160$ and $\log A_2<168$. The same maximum bound gives $w\le 3{,}700{,}000(k+3)^2+1$ for $k=\lfloor\log_2 e\rfloor\ge50$. Together with $e\le3a+200$ and the binary weight inequality this would give $2^k\le e\le20{,}000{,}000(k+4)^2$, already impossible at $k=50$ and thereafter. Thus $e<2^{50}$.

For each such $r,d'$ test $r^e\equiv-C-1\pmod{2^{96}}$. The search includes every $r=2^v d-1>61$ with no prime divisor through 61, allowing composite candidates. For odd $e$ the starting residue is $r$ modulo $2^{v_2(r^2-1)}$. Each lift is unique. As soon as the next exponent increment is at least $2^{50}$ the checker compares the existing power with the full 96-bit residue. Among 118,281 candidate bases and 86,908,450 cofactor pairs there are zero survivors. An independent replay expressed both sides as signed powers of 5 modulo $2^{96}$ and solved the resulting linear congruence for $e$. It obtained the same counts and zero survivors. This contradicts $w\ge99$, completing the reduction to $a\le195$. [Congruence checker](one_large_odd_lifts.cpp)

## Exact finite calculation

For each binary exponent the checker verifies the seed factorizations by exact multiplication and recursive Lucas certificates. A repeated factor other than $r$ in $B$ eliminates the exponent. For each remaining case start with the seeds and $r$, then process their successors until all reached odd bases have been processed. After removing the small prime factors and occurrences of $r$, the residual above 61 in all odd rows must either be empty or consist of one simple exterior prime appearing once. If $r$ itself is a large nonseed, no further exterior prime is possible. For an actual solution every prime is reached: an omitted simple prime would require an omitted simple odd supplier, which would be strictly larger. Taking the largest omitted prime gives a contradiction.

The checker keeps a composite residual candidate during the search, so it can only add candidates. It requires explicit primality verification if such an exterior candidate survives the identity. No exterior candidate survives here. The 1,259,296 small-base cases and 11,550 large-base cases give only $90=2\cdot3^2\cdot5$ with successor product $3\cdot10\cdot6=180$. A separate replay assigned the prime valuations in decreasing order across all 1,270,846 cases and gave the same result. The classification uses the cited Diophantine theorem, the written bounds and exact arithmetic. [Checker](one_large_nonseed.py) [Seed factorizations and primality certificates](binary_seeds_195.json)

```sh
python3 research/Erdos1052/one_large_nonseed.py
c++ -std=c++17 -O3 research/Erdos1052/one_large_odd_lifts.cpp -o /tmp/oma-one-large-lifts
/tmp/oma-one-large-lifts
```
