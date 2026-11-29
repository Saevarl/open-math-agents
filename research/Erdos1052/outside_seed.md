# Reducing finiteness to primes outside the binary successor

For a unitary perfect number $n$ let $a=v_2(n)$ and $B=2^a+1$.
The full finiteness conjecture is equivalent to a uniform upper bound on
the odd prime divisors of $n$ that do not divide $B$.

There is an effective classification at any proposed bound $P\ge16$.
At $P=672$ it gives exactly the five known numbers, with no separate
restriction on the size or number of prime factors of $B$. In particular,
any sixth number must contain an odd prime above 672 that does not divide
its binary successor.

## Why a fixed bound gives a finite calculation

Suppose every odd prime of $n$ above $P$ divides $B$. Put
$A_P=\sum_{2<p\le P,\ p\ \mathrm{prime}}v_2(p+1)$ and
$j=\lfloor\log_2(P+1)\rfloor$. Each prime divisor of $B$ returns at most
two units in the valuation of $\sigma^*(n)$ at 2. The number of distinct
prime factors of $B$ above $P$ is at most $a/j$, since their product is at
most $2^a+1<2^{a+1}$. Therefore

$$
a+1\le A_P+2a/j,\qquad
a\le\left\lfloor\frac{(A_P-1)j}{j-2}\right\rfloor .
$$

For each of the finitely many $a$, all possible bases belong to the primes
through $P$ together with the prime factors of $2^a+1$. For any finite set
of allowable bases $S$, a row $(p,e)$ supported there must satisfy

$$
p^e+1\mid e\,(p+1)_2\prod_{q\in S,\,q\text{ odd},\,q\ne p}
q^{v_q(p^{q-1}-1)}.
$$

The right side is a constant times $e$, so the admissible exponents are
effectively enumerable. Test the valuation balances to recover every
solution. The converse implication in the equivalence follows by taking
the maximum over a finite set. [Binary-return lemma](seed_primes.lean)
[Odd-prime valuation identity](exponent_product.lean)
[Complete search by successor closure](smooth_support.md)

## Certificate through 672

Here $A_P=239$ and the binary upper bound is 306. The certificate uses
three elementary tests. All calculations use integers.

- At 274 exponents, a certified prime $q>P$ divides $B$ and cannot have a
  successor supported on the allowable primes. For any $e$ with $v_2(e)=i$,
  $q^{2^i}+1$ divides $q^e+1$. At each $0\le i\le a$, compute its gcd
  with $B$ by repeated modular squaring. If that gcd is one,
  $i\ge1$, and $2^{i+1}\ge P$, every odd prime of $q^{2^i}+1$ exceeds
  $P$ by its multiplicative order. The odd part exceeds one since
  $q^{2^i}+1\equiv2\pmod8$. Otherwise divide out all prime factors
  shared with the gcd or with the product of the primes through $P$.
  A residual factor above one excludes that $i$. For $i>a$, every odd
  factor exceeds both $B$ and $P$, so the same obstruction holds.
- At four exponents the high seed primes are too few to supply the required
  binary valuation. Remove the small primes from $B$. Group the remaining
  prime factors according to the least $d$ such that they divide $2^d+1$,
  using gcds in increasing order of $d\mid a$ with $a/d$ odd. Remove the
  entire part supported on each gcd, including repeated powers. Every
  prime in its group equals $1\bmod 2d$ by its exact multiplicative
  order. Trial division in that progression, followed when necessary by
  the product of the smallest possible distinct remaining progression
  members, bounds the number of remaining factors. Each contributes at
  most two units. When $a$ is even each contributes just one since $-1$
  is a square modulo every such odd prime.
- The remaining 28 exponents have complete certified factorizations of
  $B$. For each, enumerate the possible rows and apply the successor
  search starting from the chosen binary row. The direct search visits
  12601 states in total. Every reported solution is checked against
  the integer product identity.

The resulting numbers are $6$, $60$, $90$, $87360$, and
$146361946186458562560000$. To reproduce the result run

```sh
python3 research/Erdos1052/outside_seed.py 672 research/Erdos1052/outside_seed_672.json
```

Factor candidates were obtained by integer factorization and from the
Cunningham Project tables. The supplied Lucas primality certificates
recursively verify the factors of each claimed prime minus one and their
order witnesses. The checker also verifies exact multiplication for every
complete seed and divisibility for every individual witness. The checker reproduces the finite calculation. The local valuation and cut
lemmas have Lean kernel proofs. A uniform bound over
all unitary perfect numbers is still missing. [Cunningham Project tables](https://homes.cerias.purdue.edu/~ssw/cun/)
[Arithmetic checker](outside_seed.py) [Certificate data](outside_seed_672.json)

## Extension through 1000

The same classification gives exactly the five known solutions when every odd prime outside the binary successor is at most 1000. This time $a\le423$. There are 388 individual successor witnesses, three binary-count exclusions, and 32 completely factored seeds. The final search visits 29,079 states. Hence **any sixth unitary perfect number has an odd prime above 1000 outside $2^a+1$**. This applies with arbitrary exponents at every prime.

Nine exponents needed additional prime certificates. PARI/GP generated elliptic-curve certificates for the large prime claims. The Python checker verifies the point orders, curve discriminants and invertibility of all denominators using integer arithmetic. For each step it obtains an affine point of exact prime order $q>(N^{1/4}+1)^2$ modulo every prime divisor of $N$. Hasse's bound rules out any prime divisor at most $\sqrt N$. The certificate chains terminate in Lucas-certified primes. [Certificate data](outside_seed_1000.json) [PARI certificate specification](https://pari.math.u-bordeaux.fr/dochtml/html/Arithmetic_functions.html)

```sh
python3 research/Erdos1052/outside_seed.py 1000 research/Erdos1052/outside_seed_1000.json
```

At **2048** the same checker again returns exactly the five known numbers. The binary bound is 752. The certificate supplies 709 individual exclusion witnesses, five binary-count exclusions, and 38 full seed factorizations. The final search visits 100,123 states. Thus a sixth number must have an odd prime **above 2048 outside its binary successor**. Wrapped decimals in the Cunningham tables were reassembled before testing as factors. For odd $k$, the two integers $2^k+1\pm2^{(k+1)/2}$ also supply candidates for $2^{2k}+1$. The replay verifies primality and divisibility independently of how the candidates were found. [Certificate through 2048](outside_seed_2048.json)

```sh
python3 research/Erdos1052/outside_seed.py 2048 research/Erdos1052/outside_seed_2048.json
```
