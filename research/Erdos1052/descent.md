# Large binary returns in a unitary perfect number

Write $a=v_2(n)$, $B=2^a+1$, $e_p=v_p(n)$, and $w_p=v_2(p^{e_p}+1)$ for odd primes dividing a unitary perfect number $n$. The weights sum to $a+1$.

**If $w_q\ge3$ and $2w_q>a+1$, some other odd prime $r$ satisfies $e_r\ge2$ and $r^{e_r}\ge 2q-1\ge2^{w_q+1}-3$.** This holds for arbitrary exponents. In particular, if all repeated odd prime powers have logarithm $o(a)$ as $a$ grows, every individual weight is eventually at most $(a+1)/2$. [Lean proof](large_return.lean)

## The divisibility behind the bound

Follow a chain starting from an odd prime $s\mid B$, with each step $p+1=kq$ for an even cofactor $k$. Along the path ending at $q$ let $W$ be the sum of $v_2(k)$. For a path of length $h$, let $U$ be the product of its cofactors and $V$ the sum of the products of the first $j$ cofactors for $0\le j<h$. Thus $s+V=Uq$ and $0\le V<U$. With $K=B/s$ we have

$$
KU(q+1)=2^a+1+K(U+V).
$$

For $2^w\mid q+1$, the positive integer $1+K(U+V)$ is divisible by $2^{\min(a,W+w)}$ and is at most $2KU$. Also $KU(q-1)<B$. Consequently

$$
2^{\min(a,W+w)}(q-1)<2(2^a+1).
$$

For $w\ge3$, the minimum must equal $W+w<a$ because $q-1\ge 2^w-2\ge6$. If $W+2w\ge a+2$, the left side is at least $(3/4)2^{W+2w}\ge3\cdot2^a$, contradicting the strict inequality. This proves $W+2w\le a+1$. [Formal chain inequality](descent.lean)

Every prime in the support is reachable from 2 using edges $p\to t$ when $t\mid p^{e_p}+1$. Take a path without repetitions to $q$. With only simple internal odd primes the preceding inequality applies, since $2^{w_q}\mid q+1$ for $w_q\ge3$. Otherwise let $r$ be the last repeated odd prime before $q$. Its next odd prime is at least $q$ because subsequent edges strictly decrease. Its even successor therefore satisfies $r^{e_r}+1\ge2q$. The formal proof uses a cut of the support to give the same alternative, including $r\ne q$. [Support cut](support_cuts.lean) [Application to prime powers](large_return.lean)

## How large three primes must be

Fix $0<\varepsilon<1/4$ and let $x=(1/4-\varepsilon)a\log a$. The primes above $x$ outside $B$ supply at least $(1/2+2\varepsilon-o(1))a$ of the binary valuation, by the mean estimate for $v_2(p+1)$ and the small contribution of primes in $B$. Unless some repeated odd prime power is at least $2^{(a+1)/2+1}-3$, two distinct primes outside $B$ must therefore exceed $x$. Stewart's large prime factor of $B$ gives a third. [Valuation estimate and Stewart's theorem](second_prime.md)

For any family with a fixed bound on every repeated odd prime power, a stronger scale follows. The number of repeated odd primes and the sum of their exponents are then bounded. For $X=2^L$ the weight supplied by primes at most $X$ is at most $(L+1)(\pi(L)+O(1))$. Take $L=\lfloor(1/2-\varepsilon)\sqrt{a\log a}\rfloor$. By the prime number theorem this is at most $(2(1/2-\varepsilon)^2+o(1))a$. Primes above $X$ in $B$ contribute at most $2\log(2^a+1)/\log X=o(a)$. Thus at least two primes above $X$ are outside $B$. The largest prime of $n$ must itself lie in $B$ once $X$ exceeds all repeated odd prime powers, since a simple odd source can only send to smaller odd primes. This gives **three distinct primes above $2^{(1/2-\varepsilon)\sqrt{a\log a}}$** for all sufficiently large $a$ (use a slightly smaller $\varepsilon$ to absorb rounding). Here $\log$ is natural. [Small-prime path-weight bound](divisor_paths.md)

## Explicit odd-exponent result for the sole repeated component 3⁷

Suppose $a\ge263$ is odd, $e_3=7$, and every odd prime other than 3 occurs to exponent at most one. At least **two distinct primes above 1,048,576 do not divide $B$**, and a third prime above 1,048,576 divides $B$. The result covers this family without further restrictions on divisors of $a$.

Let $P=2^{20}$. For each simple prime $p\le P$ whose $p+1$ has a simple odd factor $t$, select one such $t$ as parent. Roots have $p+1=2^k3^j$. The paths are disjoint since a simple prime can be spent only once. The forced path $23,137,547$ is complete, including its upper endpoint because $547\mid3^7+1$. Together with $3^7$ these primes supply eight binary units. The binary row and the successors of 23 and 137 use at least three of the seven available factors of 3. All other roots together have $\sum j\le4$.

The checker sieves primes through $P$ and factors $p+1$ exactly. It removes impossible rows, including any row demanding a square of a simple prime. It bounds the weight available on a path from each remaining root by taking a longest path in the resulting finite directed graph. All six eligible Mersenne roots together contribute at most 115 units. A four-slot integer calculation gives at most 72 units from the other roots. The small primes thus supply at most $8+115+72=195$ units. This path argument uses the simple-prime graph from Graham's squarefree-odd-part argument. [Earlier graph and path construction](three_smooth_sources.py) [Graham's paper](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)

Assume at most one prime above $P$ is outside $B$. Every Mersenne prime above $P$ is $7\bmod 8$ and cannot divide $B$, leaving at most one additional Mersenne root. Outside the fixed path there are therefore at most $6+1+4=11$ paths in the entire support. A simple prime dividing $B$ can only occur at the end of such a path, since its occurrence in $B$ already spends it. Its weight is at most two. For each large seed $s$ of weight two assign a prime $t\equiv2\pmod3$. Use $s$ if $s\equiv2\pmod3$. Otherwise $(s+1)/4\equiv2\pmod3$ has such a prime factor $t$. Two seeds cannot spend the same simple prime, and no seed is available as another seed's child. Neither 23 nor 137 can be assigned, since both are already spent and neither divides $B$. At most four more primes $2\bmod3$ can occur, from the remaining valuation at 3. Total weight from large seeds is therefore at most $11+4=15$. [Seed residue bound](seed_primes.lean)

The remaining large prime can supply at most $(a+1)/2$ by the proved return theorem, since the sole repeated odd component is 2187. Thus $a+1\le195+15+(a+1)/2$, or $a\le419$. The 79 odd exponents from 263 to 419 have individual certificates. The checker follows forced prime rows, stopping on an excess valuation or on a residual in the odd successors after removing all prime factors through $P$. Under the one-large-nonseed assumption any nontrivial residual product must equal that unique prime, since repetition or overlap with $B$ violates the valuation identity. In four cases a failed Fermat test proves the product composite. In 27 cases its implied binary weight leaves the total below $a+1$. The other 48 cases violate multiplicity directly. The largest prime above $P$ must divide $B$ by the preceding largest-prime argument.

The general divisibility theorems have Lean kernel proofs. The explicit cutoff uses the written reduction and the following integer-certificate replay. The large-prime witnesses use Lucas or elliptic-curve certificates with prime terminal factors. [Checker](descent_cutoff.py) [Certificate](descent_cutoff_1048576.json)

```sh
python3 research/Erdos1052/descent_cutoff.py 1048576 research/Erdos1052/descent_cutoff_1048576.json
```

## Replaying the Lean proofs

In the existing OMA checkout after setup and building the merged reduction for Erdős #1052 R1, run the following from the repository root. The temporary directory holds the three imported research modules.

```sh
(
  cd .oma/formal-conjectures || exit 1
  cache=$(mktemp -d)
  trap 'rm -rf -- "$cache"' EXIT
  export PATH="$HOME/.elan/bin:$PATH"
  for module in support_cuts descent seed_primes; do
    lake env lean --root=../../research/Erdos1052 -o "$cache/$module.olean" \
      "../../research/Erdos1052/$module.lean" || exit 1
  done
  for module in large_return nonseed_count component_size; do
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean "$2"' _ \
      "$cache" "../../research/Erdos1052/$module.lean" || exit 1
  done
)
```

The axiom output for the main theorems contains only propositional extensionality, classical choice and quotient soundness.
