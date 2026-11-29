# Unitary perfect numbers with bounded prime divisors

An exhaustive computation gives exactly five unitary perfect numbers all of whose
prime divisors are at most 1048576. Their values are

$$
6,\quad 60,\quad 90,\quad 87360,\quad 146361946186458562560000.
$$

There is no cutoff on the size of the number or on its prime-power components.
The procedure below works for any specified finite prime bound. The local
valuation identity and the cut property are formalized in Lean. Generation of
the finite arithmetic data and the encoding of the valuation equations are
justified below. The final Boolean unsatisfiability certificates are replayed
by the Lean standard library's LRAT checker.

Wall proved in 1987 that any further example has an odd **prime-power component**
larger than $2^{15}$. The cutoff here is on the prime base. Wall also
identified the fifth number and proved its position in the increasing
sequence. [Largest odd component](https://doi.org/10.1080/00150517.1987.12429672)
[Fifth unitary perfect number](https://doi.org/10.4153/CMB-1975-021-9)

## Complete enumeration of exponents at each base

Fix a prime bound $P$, and let $p$ be a prime at most $P$. A candidate exponent
$e\ge1$ must have $p^e+1$ supported on primes at most $P$. At an odd prime
$q\ne p$, write $r=\operatorname{ord}_q(p)$. The prime $q$ divides $p^e+1$
exactly when $r=2d$ is even and $e\equiv d\pmod{2d}$. On a hit,

$$
v_q(p^e+1)=v_q(p^{q-1}-1)+v_q(e)=v_q(p^d+1)+v_q(e).
$$

The first equality follows from lifting the exponent and is checked in Lean.
The second follows by applying the same identity at $d$, since $d<q$.
The binary contribution satisfies $(p^e+1)_2\le(p+1)_2$, where $(x)_2$
denotes the largest power of two dividing $x$. Consequently

$$
p^e+1\ \Bigm|\ e(p+1)_2
\prod_{q\le P,\; q\text{ hits}}q^{v_q(p^{q-1}-1)}
$$

whenever $p^e+1$ has no prime divisor above $P$. The product is only over
odd primes $q\ne p$. This also holds at $p=2$.
[Formal valuation identity](exponent_product.lean)

Let $b(x)=\lfloor\log_2 x\rfloor+1$, $h=b(p)-1$ and $b_0=b((p+1)_2)$.
For each $d$, let $w_d$ be the sum of $b(q^{v_q(p^{q-1}-1)})$ over the primes
of order $2d$. A necessary condition for smoothness is

$$
eh\le b(e)+b_0+\sum_{d:\ e\equiv d\ (2d)} w_d .
$$

Take $L$ to be a power of two with $Lh>b(L)+b_0+\sum_d w_d$.
The function $eh-b(e)$ is nondecreasing on the positive integers, so
every candidate has $e<L$. Test the sharper inequality for every $e<L$,
then divide $p^e+1$ by the primes up to $P$ to establish its exact
factorization or discard it. The optional C implementation tests
$p^d\equiv-1\pmod{q^j}$ to compute the prime power. If the next modulus
exceeds its word size it substitutes the conservative bound $db(p)+1$
from $q^{v_q(p^d+1)}\le p^d+1$. Every survivor still goes through exact
Python integer division. [Reference enumeration](smooth_support.py)
[Compiled exponent screen](smooth_exponents.c)

## Why a search can start at two

Let $S$ be the prime divisors of a unitary perfect number and put an edge
$p\to q$ when $q\mid p^{e_p}+1$. Every nonempty proper subset $T$ has an edge
to its complement $U$. To see this put

$$
x=\prod_{p\in T}p^{e_p},\quad u=\prod_{p\in T}(1+p^{e_p}),\qquad
y=\prod_{p\in U}p^{e_p},\quad v=\prod_{p\in U}(1+p^{e_p}).
$$

We have $x<u$, $y<v$ and $uv=2xy$. If $u$ and $y$ were coprime, $u$ would
divide $2x$. Since $2x/u=v/y>1$ and $2x/u<2$, this is impossible.
A common prime gives the required edge. In particular all primes are
reachable from 2, as the reachable set is closed under outgoing edges.
[Formal cut theorem](support_cuts.lean)

For each possible $a=e_2$ fix the row for 2 and follow all possible
successors. Discard an odd row whenever its binary valuation exceeds $a+1$.
At each prime bound the incoming valuation by summing, over source primes,
the largest contribution from any surviving row at that source. Discard a
row if this bound is below its required input, or if any single outgoing
valuation exceeds every available capacity at its target. Remove unreachable
vertices and repeat until stable. All these removals preserve every solution.
The cut theorem ensures that it suffices to generate rows at reachable bases.

## Enforcing the balances

Choose at most one row at each prime, and require the prescribed row at 2.
Repeated occurrences of the Boolean variable for a row count its valuation
at a target prime $q$. Binary-tree sums produce indicators for each positive
threshold through one more than the largest target capacity. When two partial
sums $L,R$ are merged into $S$, impose both implications
$L\ge i,\ R\ge j\Rightarrow S\ge i+j$ and
$S\ge i+j+1\Rightarrow(L\ge i+1\text{ or }R\ge j+1)$. They force precisely
the threshold indicators of the ordinary integer sum.

At a selected row $(q,e)$ the sum must be exactly $e+\mathbf1_{q=2}$.
Positive incoming sum forces a selected row. Conversely, the zero input at
every absent prime and the exact input at every selected prime imply
$\prod(p^e+1)=2\prod p^e$ by unique factorization.

For each satisfying assignment, reconstruct $n$ and check the product equality
directly. Block that set of selected rows. Any strict extension of those rows
has unitary abundancy greater than two. Verify the final unsatisfiability
certificate separately for each binary exponent. The arithmetic reduction to
the Boolean formulas is a written proof. [Balance enumeration](smooth_balance.py)
[LRAT verification program](check_smooth_lrat.lean)

## Reproduction

Use the Lean toolchain pinned in the Open Math Agents formal-conjectures
checkout. From the Open Math Agents repository root, run the following with
its Lean tools and CaDiCaL on the path.

```sh
mkdir -p .oma
export PATH="$HOME/.elan/bin:$PATH"
export ELAN_TOOLCHAIN="$(cat .oma/formal-conjectures/lean-toolchain)"
lean -c .oma/smoothLRAT.c research/Erdos1052/check_smooth_lrat.lean
leanc -O2 -o .oma/smoothLRAT .oma/smoothLRAT.c
cc -O3 -std=gnu11 research/Erdos1052/smooth_exponents.c -o .oma/smoothExponents
python3 research/Erdos1052/smooth_balance.py 1048576 "$(lean --print-prefix)/bin/cadical" .oma/smoothLRAT --screen .oma/smoothExponents
```

Omitting the optional screen selects the arbitrary-precision Python
implementation. Running `python3 research/Erdos1052/smooth_support.py 10000`
checks a smaller cutoff by direct branching, with no SAT solver. It visits
619620 states. At 3000 it visits 85820 states. A separate unpruned branching
calculation at 3000 visited 1212757 states and found the same five numbers.

At $P=262144$ there are 35 possible binary exponents, the largest being 78.
All 35 final LRAT certificates passed, and the largest formula used 13941 variables.
The Python exponent screen independently produced the same branch counts and
solutions. The C and Python row lists also agree for every base at $P=3000$.

At $P=1048576$ all 39 final LRAT certificates passed, the maximum binary
exponent was again 78, and the largest formula used 20228 variables.
The two prime bounds are combined in [the second-prime result](second_prime.md).

For the full conjecture the largest prime divisor may be arbitrarily large.
These finite certificates leave that possibility open.
