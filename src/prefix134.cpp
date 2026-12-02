/* Exact parity-prefix certificate for the m=134 bottleneck.
   The companion Python script generates the directed integer coefficients. */
#include <algorithm>
#include <array>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <gmpxx.h>

using Wide = unsigned __int128;
constexpr uint64_t fixed_scale = UINT64_C(1) << 60;
#include "prefix_constants.h"

static Wide power_of_two(int bit) {
    return Wide(1) << bit;
}

static mpz_class as_gmp(Wide n) {
    mpz_class result = static_cast<uint64_t>(n >> 64);
    result <<= 64;
    result += static_cast<uint64_t>(n);
    return result;
}

static bool passes_six_minima(Wide start) {
    mpz_class x = as_gmp(start);
    for (int i = 1; i <= 6; ++i) {
        x += 1;
        unsigned long k = mpz_scan1(x.get_mpz_t(), 0);
        x >>= k;
        mpz_class multiplier;
        mpz_ui_pow_ui(multiplier.get_mpz_t(), 3, k);
        x *= multiplier;
        x -= 1;
        x >>= mpz_scan1(x.get_mpz_t(), 0);
        /* It suffices to use the weaker gate at i=5 for this direct check. */
        const unsigned gate = i == 6 ? 144 : 81;
        if (mpz_sizeinbase(x.get_mpz_t(), 2) <= gate) return false;
    }
    return true;
}

struct Counts {
    uint64_t nodes = 0, direct_nodes = 0, candidates = 0, rejected = 0;
    int max_depth = 0;
};

static int gate_at(int index) {
    if (index >= 6) return 144;
    return index == 5 ? 91 : 81;
}

static void visit(int t, int s, int run, bool last_odd, Wide r, Wide z,
                  Wide odd_power, uint64_t d, Wide lower, Wide upper, Counts& counts) {
    ++counts.nodes;
    counts.max_depth = std::max(counts.max_depth, t);

    /* x_0 = r + 2^t*v and x_t = z + 3^s*v for this parity prefix. */
    const Wide step = power_of_two(t);
    const Wide min_v = lower > r ? (lower-r+step-1) >> t : 0;
    if (upper < r) return;
    const Wide max_v = (upper-r) >> t;
    if (min_v > max_v) return;
    if (max_v-min_v < 2 || t == 75) {
        ++counts.direct_nodes;
        for (Wide v=min_v; v<=max_v; ++v) {
            ++counts.candidates;
            if (!passes_six_minima(r+step*v)) ++counts.rejected;
        }
        return;
    }

    for (int bit=0; bit<=1; ++bit) {
        if (t == 0 && bit == 0) continue;
        const bool starts_run = bit == 1 && !last_odd;
        const int next_run = run + starts_run;
        /* x_t < 2^121 through depth 75, so it cannot be x_6. */
        if (next_run >= 6) continue;
        const Wide max_state = z+odd_power*max_v;
        if (starts_run && t > 0 && max_state < power_of_two(gate_at(next_run))) continue;
        if (bit == 0) {
            const int next_gate = gate_at(next_run+1);
            /* Even steps until the next odd minimum can only decrease x. */
            if (next_gate >= 128 || max_state/2 < power_of_two(next_gate)) continue;
        }

        const int parity = bit ^ static_cast<int>(z & 1);
        const Wide next_r = r+step*parity;
        const Wide representative = z+odd_power*parity;
        const Wide next_z = bit ? (3*representative+1)/2 : representative/2;
        const Wide next_power = bit ? odd_power*3 : odd_power;
        const int next_s = s+bit;
        const uint64_t next_d = d+(bit ? term[t][s] : 0);
        if (next_d >= 4*fixed_scale) continue;

        const Wide u_upper = sup[t+1][next_s];
        const Wide star = Wide(next_d)+u_upper;
        Wide next_lower = ((star-1)*lower_coeff) >> 32;
        next_lower = next_lower >= 5 ? next_lower-5 : 0;
        const Wide h_upper = Wide(next_d)+next_s+1+(bit ? u_upper : 0);
        const Wide next_upper = ((h_upper*upper_coeff[next_run]) >> 32)+1;
        const Wide intersection_lo = std::max(lower,next_lower);
        const Wide intersection_hi = std::min(upper,next_upper);
        if (intersection_lo <= intersection_hi)
            visit(t+1, next_s, next_run, bit, next_r, next_z, next_power, next_d,
                  intersection_lo, intersection_hi, counts);
    }
}

int main() {
    Counts counts;
    visit(0,0,-1,false,0,0,1,0,power_of_two(71),power_of_two(74),counts);
    const uint64_t survivors = counts.candidates-counts.rejected;
    std::printf("nodes=%" PRIu64 " max_depth=%d direct_nodes=%" PRIu64
                " candidates=%" PRIu64 " rejected=%" PRIu64 " survivors=%" PRIu64 "\n",
                counts.nodes, counts.max_depth, counts.direct_nodes, counts.candidates,
                counts.rejected, survivors);
    return survivors != 0;
}
