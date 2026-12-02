// Directed parity-prefix search for the last m=135 lattice point.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <gmpxx.h>

using U = unsigned __int128;
static constexpr uint64_t F = UINT64_C(1) << 52;
#include <cluster_constants.h>

static U power3[81];
static U twopow(int k) { return U(1) << k; }

static U readwide(const std::string& digits) {
    U n = 0;
    for (char c : digits) n = 10 * n + unsigned(c - '0');
    return n;
}

static mpz_class as_gmp(U n) {
    mpz_class z = (uint64_t)(n >> 64);
    z <<= 64;
    z += (uint64_t)n;
    return z;
}

static int ctz(U n) {
    uint64_t low = (uint64_t)n;
    return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll((uint64_t)(n >> 64));
}

// x is the minimum at index i-1. The GMP continuation can use later
// known gates when a complete sequence exceeds the native integer width.
static bool big_test(U x, int i) {
    mpz_class y = as_gmp(x);
    for (; i <= 12; ++i) {
        y += 1;
        unsigned long k = mpz_scan1(y.get_mpz_t(), 0);
        y >>= k;
        mpz_class p;
        mpz_ui_pow_ui(p.get_mpz_t(), 3, k);
        y *= p;
        y -= 1;
        y >>= mpz_scan1(y.get_mpz_t(), 0);
        int gate = i >= run_count ? 144 : gates[i];
        if (mpz_sizeinbase(y.get_mpz_t(), 2) <= unsigned(gate)) return false;
    }
    return true;
}

static bool passes_gates(U x) {
    if (!(x & 1)) return false;
    for (int i = 1; i <= run_count; ++i) {
        U odd = x + 1;
        int k = ctz(odd);
        odd >>= k;
        if (k >= 80 || odd > ~U(0) / power3[k]) return big_test(x, i);
        U top = odd * power3[k] - 1;
        x = top >> ctz(top);
        if (i == run_count || x < twopow(gates[i])) return false;
    }
    std::abort();
}

struct Case {
    int k, l;
    U a_low, a_high;
    U nodes = 0, direct = 0, survivors = 0;
};

// At depth t, start = r + step*v and current iterate = z + slope*v.
// j is the zero-based index of the most recent odd run.
static void visit(Case& record, int t, int s, int j, bool last_odd,
                  U r, U step, U z, U slope, uint64_t d, U low, U high) {
    ++record.nodes;
    if (r > high) return;
    U vmin = low > r ? (low - r + step - 1) / step : 0;
    U vmax = (high - r) / step;
    if (vmin > vmax) return;
    if (vmax - vmin < 32) {
        for (U v = vmin; v <= vmax; ++v) {
            ++record.direct;
            U y = r + step * v;
            if (passes_gates(y)) {
                ++record.survivors;
                std::cerr << "survivor " << record.k << " " << record.l << " " << as_gmp(y) << "\n";
            }
        }
        return;
    }
    if (t >= 75) std::abort();
    U max_state = z + slope * vmax;
    for (int bit = 0; bit <= 1; ++bit) {
        if (t == 0 && !bit) continue;
        int next_j = j + (bit && !last_odd);
        if (next_j >= run_count) continue;
        if (bit && !last_odd && t && max_state < twopow(gates[next_j])) continue;
        if (!bit && (next_j + 1 >= run_count || max_state / 2 < twopow(gates[next_j + 1]))) continue;
        int c = bit ^ int(z & 1);
        U child_r = r + step * c;
        U value = z + slope * c;
        U child_z = bit ? (3 * value + 1) / 2 : value / 2;
        U child_slope = bit ? 3 * slope : slope;
        int child_s = s + bit;
        uint64_t child_d = d + (bit ? term[t][s] : 0);
        // During at most seven forward runs a viable prefix always has D<8.
        if (child_d >= 8 * F) continue;
        U u = sup[t + 1][child_s];
        U lb = ((child_d + u - 1 + record.a_low) * lower_coeff) >> 32;
        lb = lb > 16 ? lb - 16 : 0;
        U upper_num = U(child_d) + child_s + 1 + (bit ? u : 0) + record.a_high;
        U ub = ((upper_num * upper_coeff[next_j]) >> 32) + 2 + (record.a_high >> 52);
        U child_low = std::max(low, lb), child_high = std::min(high, ub);
        if (child_low <= child_high)
            visit(record, t + 1, child_s, next_j, bit, child_r, 2 * step,
                  child_z, child_slope, child_d, child_low, child_high);
    }
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream input(argv[1]);
    if (!input) return 2;
    power3[0] = 1;
    for (int k = 1; k <= 80; ++k) power3[k] = 3 * power3[k - 1];
    int k, l;
    std::string base, mod, lo, hi, al, ah;
    U classes = 0, nodes = 0, direct = 0, survivors = 0;
    while (input >> k >> l >> base >> mod >> lo >> hi >> al >> ah) {
        Case record{k, l, readwide(al), readwide(ah)};
        U r = readwide(base), step = readwide(mod);
        visit(record, 0, 0, -1, false, r, step, r, step, 0, readwide(lo), readwide(hi));
        ++classes;
        nodes += record.nodes;
        direct += record.direct;
        survivors += record.survivors;
        std::cout << "k=" << k << " l=" << l << " nodes=" << as_gmp(record.nodes)
                  << " direct=" << as_gmp(record.direct) << " survivors=" << as_gmp(record.survivors) << "\n";
    }
    if (!input.eof() || !classes) return 2;
    std::cout << "classes=" << as_gmp(classes) << " nodes=" << as_gmp(nodes)
              << " direct=" << as_gmp(direct) << " survivors=" << as_gmp(survivors) << "\n";
    return survivors != 0;
}
