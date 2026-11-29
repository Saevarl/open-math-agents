// Check the 2-adic obstruction when the sole repeated prime r > 61
// is a seed, e is odd, and r+1 divides the cofactor C in r^e+1=CQ.
// All products in a congruence are unsigned, so overflow preserves low bits.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using U = unsigned __int128;
using Count = std::uint64_t;
constexpr std::array<unsigned, 17> primes{
    3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
constexpr unsigned bits = 96;
constexpr U mask = (U(1) << bits)-1;
constexpr unsigned subsets = 1u << primes.size();

unsigned valuation(U value) {
    unsigned count = 0;
    while ((value & 1) == 0) {
        ++count;
        value >>= 1;
    }
    return count;
}

bool odd_exponent_possible(U r, U divisor, unsigned start,
                           const std::array<U, bits>& powers) {
    U target = (-divisor-1) & mask;
    if (((r ^ target) & ((U(1)<<start)-1)) != 0) return false;
    U value = r;
    // Start with exponent 1 mod 2. At bit j the exponent toggle is
    // 2^(j-start+1). Once it reaches 2^50 only the existing lift is eligible.
    for (unsigned j=start; j<bits && j-start+1<50; ++j) {
        if (((value ^ target) >> j) & 1) value = (value*powers[j]) & mask;
    }
    return value == target;
}

int main() {
    std::vector<U> products(subsets,1);
    for (unsigned i=0;i<primes.size();++i)
        for (unsigned s=0;s<(1u<<i);++s)
            products[s | (1u<<i)] = products[s]*primes[i];

    Count bases=0, cases=0, hits=0;
    for (unsigned v : {1u,2u}) {
        for (unsigned s=0;s<subsets;++s) {
            U r = (products[s]<<v)-1;
            if (r<=61) continue;
            bool composite=false;
            for (unsigned p : primes) if (r%p==0) composite=true;
            if (composite) continue;
            ++bases;
            unsigned start = valuation(r-1)+valuation(r+1);
            if (start>=bits || r>mask) return 2;
            std::array<U,bits> powers{};
            U power = (r*r) & mask;
            for (unsigned j=start;j<bits;++j) {
                U next_mask = (U(1)<<(j+1))-1;
                if ((power & next_mask) != (U(1)<<j)+1) return 3;
                powers[j] = power;
                power = (power*power) & mask;
            }
            unsigned complement=(subsets-1)^s;
            for (unsigned t=complement;;t=(t-1)&complement) {
                ++cases;
                if (odd_exponent_possible(r,(r+1)*products[t],start,powers)) ++hits;
                if (t==0) break;
            }
        }
    }
    std::cout << "candidate bases, cofactor pairs, congruence survivors: "
              << bases << " " << cases << " " << hits << "\n";
    return hits ? 1 : 0;
}
