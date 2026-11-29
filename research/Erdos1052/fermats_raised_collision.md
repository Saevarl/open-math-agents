# Forced raised primes below successor paths from 17 and 257

Let $n$ be unitary perfect, $e_r=v_r(n)>0$, and call an odd prime raised if its full exponent exceeds $\max(1,v_p(2^{v_2(n)}+1))$. Then

* If $17\mid n$, either $256\mid e_{17}$ or there is a raised prime other than 17 at most 41,761.
* If $257\mid n$, either $1024\mid e_{257}$ or there is a raised prime other than 257 at most 65,537.

In particular, if the excess is a positive power of 17 or of 257, the corresponding divisibility restriction on the full exponent holds at every binary exponent. The source prime itself need only divide $n$ in the two statements. If $v_2(v_2(n))=2$ or $3$, respectively, 17 or 257 is automatically a seed because $2^{v_2(n)}+1$ is divisible by $2^4+1$ or $2^8+1$. [Seed identity and definition of excess](raised_forest.md)

## Why two paths force a raised prime

Let $t=v_2(e_r)$. Since $e_r/2^t$ is odd, $r^{2^t}+1$ divides $r^{e_r}+1$. A path $(q_1,\ldots,q_s)$ starts with an odd prime divisor of $r^{2^t}+1$ and continues by $q_{i+1}\mid q_i+1$. Every prime in a listed path is different from $r$. Suppose they are all unraised. An unraised odd prime reached from an odd successor is a simple nonseed and occurs exactly once in the product of all odd successors. Induction then forces each path component to have full exponent one. Two different source components demanding the same final prime contradict that uniqueness. A square of a target dividing one source successor also contradicts it. This reasoning uses no information about raised primes elsewhere in the number. [Odd successor identity](external_supply.md)

For example, at $r=257,t=9$ the prime $40961$ divides $257^{512}+1$. Its successor is divisible by both 3 and 6827. The successor of 6827 also demands 3. Therefore one of $3,6827,40961$ must be raised. At $r=17,t=7$ the prime 3329 divides $17^{128}+1$, and $3^2\mid3330$. This forces 3 or 3329 to be raised.

The checker verifies two paths or a square for every $0\le t\le7$ at 17 and every $0\le t\le9$ at 257. All primality tests have order certificates, and the first divisibility in each path is tested by modular exponentiation. The largest prime used in the respective consecutive ranges is 41,761 or 65,537. The same file includes additional witnesses at $t=12,13$ for 17 and $t=11,12,14,15,16,18$ for 257. The witnesses exclude these valuations when the given base is the sole raised prime. [Arithmetic certificates](fermats_raised_collision.py)

Claude Fable identified the persistence under odd multiplication and the obstruction through $t=6$ at both bases. Saevarl with Codex (gpt-6.2-astra) independently constructed and checked the paths, extended their ranges and obtained the bounds on the second raised prime. The general deduction is a written proof. To replay the arithmetic, run from the repository root with Python assertions enabled and GNU factor on PATH.

~~~sh
python3 research/Erdos1052/fermats_raised_collision.py
~~~
