/* Screen exponents of a prime p whose successor p^e+1 may have all prime
   factors at most P. Input is one base per line. Python checks each survivor
   by exact trial division. Compile with a C compiler supporting __uint128_t. */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef uint64_t u64;

static unsigned bits(u64 x) {
    return 64u - (unsigned)__builtin_clzll(x);
}

static u64 power_mod(u64 p, unsigned e, u64 modulus) {
    u64 answer = 1;
    p %= modulus;
    if (modulus <= UINT32_MAX) {
        while (e) {
            if (e & 1u) answer = answer * p % modulus;
            p = p * p % modulus;
            e >>= 1;
        }
    } else {
        while (e) {
            if (e & 1u) answer = (u64)((__uint128_t)answer * p % modulus);
            p = (u64)((__uint128_t)p * p % modulus);
            e >>= 1;
        }
    }
    return answer;
}

static unsigned half_order(unsigned p, unsigned q, const unsigned *least) {
    unsigned order = q - 1;
    for (unsigned m = q - 1; m > 1;) {
        unsigned t = least[m];
        while (m % t == 0) m /= t;
        while (order % t == 0 && power_mod(p, order/t, q) == 1) order /= t;
    }
    return (order & 1u) ? 0 : order/2;
}

static u64 valuation_bits(unsigned p, unsigned q, unsigned d) {
    u64 power = q;
    while (power <= UINT64_MAX/q) {
        u64 next = power*q;
        if (power_mod(p, d, next) != next-1) return bits(power);
        power = next;
    }
    /* The true q-power divides p^d+1. This fallback is an upper bound. */
    return (u64)d * bits(p) + 1;
}

static int screen(unsigned p, unsigned bound, const unsigned *primes,
                  unsigned count, const unsigned *least) {
    unsigned base = bits(p)-1;
    unsigned binary = bits((p+1u) & (0u-(p+1u)));
    u64 total = binary;
    u64 *weights = calloc(bound/2+1u, sizeof(*weights));
    if (!weights) return 1;
    for (unsigned i = 0; i < count; ++i) {
        unsigned q = primes[i];
        if (p == q) continue;
        unsigned d = half_order(p, q, least);
        if (d) {
            u64 weight = valuation_bits(p, q, d);
            weights[d] += weight;
            total += weight;
        }
    }
    u64 limit = 2;
    while (limit*base <= total+bits(limit)) limit *= 2;
    u64 *budgets = calloc(limit, sizeof(*budgets));
    if (!budgets) { free(weights); return 1; }
    for (unsigned d = 1; d <= bound/2; ++d)
        if (weights[d])
            for (u64 e = d; e < limit; e += 2*d) budgets[e] += weights[d];
    printf("%u", p);
    for (u64 e = 1; e < limit; ++e)
        if (e*base <= budgets[e]+binary+bits(e)) printf(" %" PRIu64, e);
    putchar('\n');
    fflush(stdout);
    free(budgets);
    free(weights);
    return 0;
}

int main(int argc, char **argv) {
    if (argc != 2) return 1;
    char *end;
    long requested = strtol(argv[1], &end, 10);
    if (*end || requested < 2 || requested > 2000000) return 1;
    unsigned bound = (unsigned)requested;
    unsigned *least = calloc(bound+1u, sizeof(*least));
    unsigned *primes = calloc(bound+1u, sizeof(*primes));
    if (!least || !primes) return 1;
    unsigned count = 0;
    for (unsigned p = 2; p <= bound; ++p) {
        if (least[p]) continue;
        if (p != 2) primes[count++] = p;
        for (unsigned j = p; j <= bound; j += p)
            if (!least[j]) least[j] = p;
    }
    unsigned p;
    while (scanf("%u", &p) == 1) {
        if (p < 2 || p > bound || least[p] != p) return 1;
        if (screen(p, bound, primes, count, least)) return 1;
    }
    free(primes);
    free(least);
    return 0;
}
