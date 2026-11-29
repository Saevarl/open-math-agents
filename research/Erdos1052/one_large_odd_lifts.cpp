// Check the 2-adic obstruction for the two supplier cases in the research notes.
// All products in a congruence are unsigned, so overflow preserves low bits.
#include <array>
#include <cstdint>
#include <stdexcept>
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

struct Lifts {
    U r;
    unsigned start;
    std::array<U,bits> powers{};

    explicit Lifts(U base) : r(base), start(valuation(r-1)+valuation(r+1)) {
        if (start>=bits || r>mask) throw std::logic_error("base outside lift range");
        U power = (r*r) & mask;
        for (unsigned j=start;j<bits;++j) {
            U next_mask = (U(1)<<(j+1))-1;
            if ((power & next_mask) != (U(1)<<j)+1) throw std::logic_error("bad toggle");
            powers[j] = power;
            power = (power*power) & mask;
        }
    }

    // Return the odd exponent below 2^limit, or zero if none matches.
    U exponent(U cofactor, unsigned limit) const {
        U target = (-cofactor-1) & mask;
        if (((r ^ target) & ((U(1)<<start)-1)) != 0) return 0;
        U value = r, e = 1;
        for (unsigned j=start; j<bits && j-start+1<limit; ++j) {
            if (((value ^ target) >> j) & 1) {
                value = (value*powers[j]) & mask;
                e += U(1)<<(j-start+1);
            }
        }
        return value==target ? e : 0;
    }
};

int large_seed_case() {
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
            Lifts lift(r);
            unsigned complement=(subsets-1)^s;
            for (unsigned t=complement;;t=(t-1)&complement) {
                ++cases;
                if (lift.exponent((r+1)*products[t],50)) ++hits;
                if (t==0) break;
            }
        }
    }
    std::cout << "candidate bases, cofactor pairs, congruence survivors: "
              << bases << " " << cases << " " << hits << "\n";
    return hits ? 1 : 0;
}

// Return the q-part of r^(q-1)-1. The guard makes the modular products exact.
U fermat_part(unsigned r, unsigned q) {
    U part=q;
    for (;;) {
        U mod=part*q;
        if (mod>(U(1)<<60)) throw std::logic_error("modulus outside exact range");
        U value=1;
        for (unsigned i=1;i<q;++i) value=value*r%mod;
        if (value!=1) return part;
        part=mod;
    }
}

struct Factor {
    unsigned q;
    U fixed;
};

void smooth_cofactors(const Lifts& lift, const std::vector<Factor>& factors,
                      unsigned i, U divisor, U cofactor, Count& cases, Count& hits) {
    if (i==factors.size()) {
        ++cases;
        U e=lift.exponent(cofactor,70);
        if (e && e%divisor==0) ++hits;
        return;
    }
    auto factor=factors[i];
    smooth_cofactors(lift,factors,i+1,divisor,cofactor,cases,hits);
    cofactor=(cofactor*factor.fixed)&mask;
    while (divisor<(U(1)<<70)) {
        smooth_cofactors(lift,factors,i+1,divisor,cofactor,cases,hits);
        divisor*=factor.q;
        cofactor=(cofactor*factor.q)&mask;
    }
}

int small_supplier_case() {
    Count cases=0,hits=0;
    for (unsigned r : primes) {
        std::vector<Factor> factors;
        U binary=U(1)<<valuation(r+1);
        U fixed=binary;
        for (unsigned q : primes) {
            if (q==r) continue;
            U part=fermat_part(r,q);
            if (fixed>=((U(1)<<90)+part-1)/part) throw std::logic_error("height cap exceeded");
            fixed*=part;
            unsigned ord=1, residue=r%q;
            while (residue!=1) {
                residue=residue*r%q;
                ++ord;
            }
            if (ord%4==2) factors.push_back({q,part});
        }
        Lifts lift(r);
        if (bits-lift.start+1 < 70) throw std::logic_error("exponent not unique");
        smooth_cofactors(lift,factors,0,1,binary,cases,hits);
    }
    std::cout << "small supplier cofactor combinations, admissible survivors: "
              << cases << " " << hits << "\n";
    return hits ? 1 : 0;
}

int main() {
    int first=large_seed_case();
    int second=small_supplier_case();
    return first || second;
}
