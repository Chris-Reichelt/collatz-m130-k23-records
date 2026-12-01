#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
#include <flint/arb.h>

/*
 * Krasikov-Lagarias 3x-Reduced Zero-Copy Jacobi + In-Place Exact Certifier (k = 4..23):
 *   - Exact 3x state-space reduction onto active residues {2, 8} mod 9
 *     (formally proved in lean/CollatzKrasikov.lean for all k >= 3).
 *   - Pointer-swapping Jacobi with on-the-fly mean normalization (zero copy pass).
 *   - Division-free Collatz-Wielandt (rmin, rmax) tracking.
 *   - Frees the ping-pong buffer before in-place float -> uint32_t exact 128-bit
 *     integer + 256-bit FLINT/Arb certification.
 *
 * Peak memory requirements:
 *   k = 20 (N =    774,840,978 active /  2,324,522,934 full):   5.8 GiB
 *   k = 21 (N =  2,324,522,934 active /  6,973,568,802 full):  17.3 GiB
 *   k = 22 (N =  6,973,568,802 active / 20,920,706,406 full):  52.0 GiB
 *   k = 23 (N = 20,920,706,406 active / 62,762,119,218 full): 155.9 GiB
 */

static uint64_t pow3_u64(int k) {
    uint64_t r = 1;
    for (int i = 0; i < k; i++) r *= 3ULL;
    return r;
}

static inline uint64_t wrap_add(uint64_t x, uint64_t inc, uint64_t mod) {
    x += inc;
    if (x >= mod) x -= mod;
    return x;
}

/* Zero-copy, division-free Jacobi sweep:
 *   nh[i] = inv_scale * (T_alpha h)[i]
 * Computes exact unscaled rmin = min_i (T_alpha h)[i] / h[i], rmax = max_i (T_alpha h)[i] / h[i],
 * and mean(nh) for next-sweep normalization.
 */
static void bellman_jacobi_fast(int k, double alpha, double inv_scale,
                                const float * __restrict__ h,
                                float * __restrict__ nh,
                                int nthreads,
                                double *out_rmin, double *out_rmax, double *out_mean_nxt) {
    uint64_t mod27   = pow3_u64(k - 3);
    uint64_t mod9    = 3ULL * mod27;
    uint64_t N       = 2ULL * mod9;
    uint64_t stride  = 2ULL * mod27;
    uint64_t stride2 = 4ULL * mod27;

    double c2  = pow(2.0, -alpha);
    double c32 = pow(1.5, alpha);
    float w_ev0  = (float)(c2 * c2 * inv_scale);
    float w_ev1  = (float)(c2 * c2 * c2 * c2 * inv_scale);
    float w_od00 = (float)(c32 * c2 * inv_scale);
    float w_od01 = (float)(c32 * c2 * c2 * c2 * inv_scale);
    float w_od02 = (float)(c32 * c2 * inv_scale);
    float w_od10 = (float)(c32 * c2 * c2 * inv_scale);
    float w_od11 = (float)(c32 * inv_scale);
    float w_od12 = (float)(c32 * inv_scale);

    double rmin_g = 1e30, rmax_g = 0.0, sum_g = 0.0;

    #pragma omp parallel num_threads(nthreads) reduction(min:rmin_g) reduction(max:rmax_g) reduction(+:sum_g)
    {
        int tid = omp_get_thread_num();
        int nth = omp_get_num_threads();
        uint64_t u_start = (mod27 * (uint64_t)tid) / (uint64_t)nth;
        uint64_t u_end   = (mod27 * (uint64_t)(tid + 1)) / (uint64_t)nth;

        uint64_t q    = 3ULL * u_start;
        uint64_t qe0  = (4ULL * q) % mod9;
        uint64_t qe1  = (16ULL * q + 14ULL) % mod9;
        uint64_t qo00 = (4ULL * u_start) % mod27;
        uint64_t qo01 = (16ULL * u_start + 6ULL) % mod27;
        uint64_t qo02 = (4ULL * u_start + 2ULL) % mod27;
        uint64_t qo10 = (8ULL * u_start + 2ULL) % mod27;
        uint64_t qo11 = (2ULL * u_start + 1ULL) % mod27;

        float rmin_f = 1e30f, rmax_f = 0.0f;
        double sum_l = 0.0;

        #define STEP_ONE(dst_i, ev_idx, w_ev, od_idx, w_od) do { \
            float m0 = h[od_idx], m1 = h[(od_idx) + stride], m2 = h[(od_idx) + stride2]; \
            float mv = (m0 < m1) ? m0 : m1; if (m2 < mv) mv = m2; \
            float val = (w_ev) * h[ev_idx] + (w_od) * mv; \
            nh[dst_i] = val; \
            sum_l += (double)val; \
            float ho = h[dst_i]; \
            if (__builtin_expect(val < rmin_f * ho, 0)) rmin_f = val / ho; \
            if (__builtin_expect(val > rmax_f * ho, 0)) rmax_f = val / ho; \
        } while(0)

        for (uint64_t u = u_start; u < u_end; u++) {
            uint64_t base_i = 6ULL * u;
            STEP_ONE(base_i,        (qe0 << 1) | 1ULL, w_ev0, qo00 << 1,          w_od00);
            STEP_ONE(base_i + 1ULL, qe1 << 1,          w_ev1, qo10 << 1,          w_od10);
            qe0 = wrap_add(qe0, 4ULL, mod9); qe1 = wrap_add(qe1, 16ULL, mod9);
            STEP_ONE(base_i + 2ULL, (qe0 << 1) | 1ULL, w_ev0, qo01 << 1,          w_od01);
            STEP_ONE(base_i + 3ULL, qe1 << 1,          w_ev1, qo11 << 1,          w_od11);
            qe0 = wrap_add(qe0, 4ULL, mod9); qe1 = wrap_add(qe1, 16ULL, mod9);
            STEP_ONE(base_i + 4ULL, (qe0 << 1) | 1ULL, w_ev0, (qo02 << 1) | 1ULL, w_od02);
            STEP_ONE(base_i + 5ULL, qe1 << 1,          w_ev1, (qo11 << 1) | 1ULL, w_od12);
            qe0 = wrap_add(qe0, 4ULL, mod9); qe1 = wrap_add(qe1, 16ULL, mod9);
            qo00 = wrap_add(qo00, 4ULL, mod27);
            qo01 = wrap_add(qo01, 16ULL, mod27);
            qo02 = wrap_add(qo02, 4ULL, mod27);
            qo10 = wrap_add(qo10, 8ULL, mod27);
            qo11 = wrap_add(qo11, 2ULL, mod27);
        }
        #undef STEP_ONE

        rmin_g = (double)rmin_f;
        rmax_g = (double)rmax_f;
        sum_g  = sum_l;
    }
    *out_rmin = rmin_g / inv_scale;
    *out_rmax = rmax_g / inv_scale;
    *out_mean_nxt = sum_g / (double)N;
}

/* In-place 128-bit integer + 256-bit FLINT/Arb exact certificate verifier (zero extra RAM).
 * Called after `nxt` is freed; quantizes `buf` in place from float to uint32_t, verifies every
 * inequality rigorously, and converts back to float for warm-starting level k + 1.
 */
static int certify_exact_inplace(int k, long a_num, long a_den, float *buf, int nthreads) {
    double t0 = omp_get_wtime();
    slong prec = 256;
    arb_t a_arb, ln2, ln32, c2, c32, c2_2, c2_3, c2_4, tmp, p, Q_arb;
    arb_init(a_arb); arb_init(ln2); arb_init(ln32); arb_init(c2); arb_init(c32);
    arb_init(c2_2); arb_init(c2_3); arb_init(c2_4); arb_init(tmp); arb_init(p); arb_init(Q_arb);

    arb_set_si(a_arb, a_num); arb_div_ui(a_arb, a_arb, (ulong)a_den, prec);
    arb_const_log2(ln2, prec);
    arb_set_ui(tmp, 3); arb_div_ui(tmp, tmp, 2, prec); arb_log(ln32, tmp, prec);
    arb_mul(tmp, a_arb, ln2, prec); arb_neg(tmp, tmp); arb_exp(c2, tmp, prec);
    arb_mul(tmp, a_arb, ln32, prec); arb_exp(c32, tmp, prec);
    arb_mul(c2_2, c2, c2, prec);
    arb_mul(c2_3, c2_2, c2, prec);
    arb_mul(c2_4, c2_2, c2_2, prec);

    const uint64_t Q = 1000000000000000ULL;
    arb_set_ui(Q_arb, Q);
    arf_t lb; arf_init(lb);
    uint64_t W_ev0, W_ev1, W_od00, W_od01, W_od02, W_od10, W_od11, W_od12;
    #define SET_W(dst, expr) do { \
        arb_mul(p, expr, Q_arb, prec); \
        arb_get_lbound_arf(lb, p, 128); \
        dst = (uint64_t)arf_get_si(lb, ARF_RND_FLOOR); \
    } while(0)

    SET_W(W_ev0, c2_2);
    SET_W(W_ev1, c2_4);
    arb_mul(tmp, c32, c2, prec);   SET_W(W_od00, tmp); W_od02 = W_od00;
    arb_mul(tmp, c32, c2_3, prec); SET_W(W_od01, tmp);
    arb_mul(tmp, c32, c2_2, prec); SET_W(W_od10, tmp);
    SET_W(W_od11, c32); W_od12 = W_od11;
    #undef SET_W

    uint64_t mod27   = pow3_u64(k - 3);
    uint64_t mod9    = 3ULL * mod27;
    uint64_t N       = 2ULL * mod9;
    uint64_t stride  = 2ULL * mod27;
    uint64_t stride2 = 4ULL * mod27;

    float hmax = 0.0f, hmin = 1e30f;
    #pragma omp parallel for num_threads(nthreads) reduction(max:hmax) reduction(min:hmin) schedule(static)
    for (uint64_t i = 0; i < N; i++) {
        float v = buf[i];
        if (v > hmax) hmax = v;
        if (v < hmin) hmin = v;
    }
    double scale = 3.0e9 / (double)hmax;
    double inv_scale = 1.0 / scale;

    uint32_t *H = (uint32_t *)buf;
    uint32_t Hmin = 0xFFFFFFFFU;
    #pragma omp parallel for num_threads(nthreads) reduction(min:Hmin) schedule(static)
    for (uint64_t i = 0; i < N; i++) {
        float fv; memcpy(&fv, &buf[i], sizeof(float));
        double v = (double)fv * scale;
        uint32_t u = (v < 1.0) ? 1U : (uint32_t)llround(v);
        memcpy(&H[i], &u, sizeof(uint32_t));
        if (u < Hmin) Hmin = u;
    }

    uint64_t fails = 0;
    double min_margin = 1e30;
    #pragma omp parallel num_threads(nthreads) reduction(+:fails) reduction(min:min_margin)
    {
        int tid = omp_get_thread_num();
        int nth = omp_get_num_threads();
        uint64_t u_start = (mod27 * (uint64_t)tid) / (uint64_t)nth;
        uint64_t u_end   = (mod27 * (uint64_t)(tid + 1)) / (uint64_t)nth;

        uint64_t q    = 3ULL * u_start;
        uint64_t qe0  = (4ULL * q) % mod9;
        uint64_t qe1  = (16ULL * q + 14ULL) % mod9;
        uint64_t qo00 = (4ULL * u_start) % mod27;
        uint64_t qo01 = (16ULL * u_start + 6ULL) % mod27;
        uint64_t qo02 = (4ULL * u_start + 2ULL) % mod27;
        uint64_t qo10 = (8ULL * u_start + 2ULL) % mod27;
        uint64_t qo11 = (2ULL * u_start + 1ULL) % mod27;

        #define CHECK_ONE(i_cur, ev_idx, w_ev, od_idx, w_od) do { \
            uint32_t m0 = H[od_idx], m1 = H[(od_idx) + stride], m2 = H[(od_idx) + stride2]; \
            uint32_t mv = (m0 < m1) ? m0 : m1; if (m2 < mv) mv = m2; \
            unsigned __int128 rhs = (unsigned __int128)(w_ev) * (unsigned __int128)H[ev_idx] \
                                  + (unsigned __int128)(w_od) * (unsigned __int128)mv; \
            unsigned __int128 lhs = (unsigned __int128)(Q + 1000ULL) * (unsigned __int128)H[i_cur]; \
            if (rhs < lhs) fails++; \
            double mg = (double)rhs / ((double)Q * (double)H[i_cur]); \
            if (mg < min_margin) min_margin = mg; \
        } while(0)

        for (uint64_t u = u_start; u < u_end; u++) {
            uint64_t base_i = 6ULL * u;
            CHECK_ONE(base_i,        (qe0 << 1) | 1ULL, W_ev0, qo00 << 1,          W_od00);
            CHECK_ONE(base_i + 1ULL, qe1 << 1,          W_ev1, qo10 << 1,          W_od10);
            qe0 = wrap_add(qe0, 4ULL, mod9); qe1 = wrap_add(qe1, 16ULL, mod9);
            CHECK_ONE(base_i + 2ULL, (qe0 << 1) | 1ULL, W_ev0, qo01 << 1,          W_od01);
            CHECK_ONE(base_i + 3ULL, qe1 << 1,          W_ev1, qo11 << 1,          W_od11);
            qe0 = wrap_add(qe0, 4ULL, mod9); qe1 = wrap_add(qe1, 16ULL, mod9);
            CHECK_ONE(base_i + 4ULL, (qe0 << 1) | 1ULL, W_ev0, (qo02 << 1) | 1ULL, W_od02);
            CHECK_ONE(base_i + 5ULL, qe1 << 1,          W_ev1, (qo11 << 1) | 1ULL, W_od12);
            qe0 = wrap_add(qe0, 4ULL, mod9); qe1 = wrap_add(qe1, 16ULL, mod9);
            qo00 = wrap_add(qo00, 4ULL, mod27);
            qo01 = wrap_add(qo01, 16ULL, mod27);
            qo02 = wrap_add(qo02, 4ULL, mod27);
            qo10 = wrap_add(qo10, 8ULL, mod27);
            qo11 = wrap_add(qo11, 2ULL, mod27);
        }
        #undef CHECK_ONE
    }

    printf("  ==> EXACT 128-BIT INT + 256-BIT ARB CERT (k=%d, alpha=%ld/%ld = %.7f, lam=%.7f, N=%llu, full=%llu): fails=%llu, min_ratio=%.9f, Hmin=%u, dyn=%.1f [%.1fs]  %s\n",
           k, a_num, a_den, (double)a_num / (double)a_den, pow(2.0, (double)a_num / (double)a_den),
           (unsigned long long)N, (unsigned long long)(3ULL * N),
           (unsigned long long)fails, min_margin, Hmin, (double)hmax / (double)hmin,
           omp_get_wtime() - t0, (fails == 0) ? "CERTIFIED" : "FAILED");
    fflush(stdout);

    #pragma omp parallel for num_threads(nthreads) schedule(static)
    for (uint64_t i = 0; i < N; i++) {
        uint32_t u; memcpy(&u, &H[i], sizeof(uint32_t));
        float fv = (float)((double)u * inv_scale);
        memcpy(&buf[i], &fv, sizeof(float));
    }

    arf_clear(lb);
    arb_clear(a_arb); arb_clear(ln2); arb_clear(ln32); arb_clear(c2); arb_clear(c32);
    arb_clear(c2_2); arb_clear(c2_3); arb_clear(c2_4); arb_clear(tmp); arb_clear(p); arb_clear(Q_arb);
    return (fails == 0);
}

int main(int argc, char **argv) {
    int max_k = 23;
    int nthreads = omp_get_max_threads();
    if (argc > 1) max_k = atoi(argv[1]);
    if (argc > 2) nthreads = atoi(argv[2]);
    if (nthreads < 1) nthreads = 1;
    if (max_k < 4) max_k = 4;
    if (max_k > 23) max_k = 23;

    printf("=== Krasikov-Lagarias 3x-Reduced Zero-Copy Jacobi Certifier (k=4..%d, threads=%d) ===\n", max_k, nthreads);
    fflush(stdout);

    /* Rational exponent targets (10^7 denominator).
     * k = 21: 0.9200 (23/25), k = 22: 0.9250 (37/40), k = 23: 0.9300 with adaptive back-off to 0.9295 (1859/2000). */
    long num_targets[24] = {
        0, 0, 0, 0,
        6890000, 7335000, 7608000, 7825000, 8031000, 8168000,
        8295000, 8417000, 8531000, 8629000, 8723000, 8810000,
        8888000, 8960000, 9028000, 9092000, 9150000, 9200000,
        9250000, 9300000
    };
    int max_sweeps[24] = {
        0, 0, 0, 0,
        80, 80, 80, 80, 80, 80,
        80, 80, 70, 70, 70, 70,
        70, 70, 80, 80, 90, 90,
        100, 120
    };
    int min_sweeps[24] = {
        0, 0, 0, 0,
        10, 10, 10, 10, 10, 10,
        10, 10, 10, 10, 10, 10,
        15, 15, 25, 30, 35, 35,
        10, 10
    };

    float *h = NULL;
    uint64_t prev_N = 0;

    for (int k = 4; k <= max_k; k++) {
        double tk = omp_get_wtime();
        uint64_t N = 2ULL * pow3_u64(k - 2);
        float *cur = (float *)malloc(N * sizeof(float));
        if (!cur) { fprintf(stderr, "OOM cur k=%d\n", k); exit(1); }

        if (h == NULL) {
            for (uint64_t i = 0; i < N; i++) cur[i] = 1.0f;
        } else {
            #pragma omp parallel for num_threads(nthreads) schedule(static)
            for (uint64_t i = 0; i < prev_N; i++) {
                float v = h[i];
                cur[i] = v;
                cur[prev_N + i] = v;
                cur[2ULL * prev_N + i] = v;
            }
            free(h);
            h = NULL;
        }

        float *nxt = (float *)malloc(N * sizeof(float));
        if (!nxt) { fprintf(stderr, "OOM nxt k=%d\n", k); exit(1); }

        long cur_num = num_targets[k];
        double a = (double)cur_num / 10000000.0;
        double rmin = 0.0, rmax = 0.0, mean_nxt = 1.0, inv_scale = 1.0;

        for (int it = 1; it <= max_sweeps[k]; it++) {
            bellman_jacobi_fast(k, a, inv_scale, cur, nxt, nthreads, &rmin, &rmax, &mean_nxt);
            float *tmp = cur; cur = nxt; nxt = tmp;
            inv_scale = 1.0 / mean_nxt;

            if (k >= 20 && (it % 5 == 0 || it == 1 || rmin > 1.00002)) {
                printf("  [k=%2d it=%3d] a=%.7f rmin=%.7f rmax=%.7f [%.1fs]\n",
                       k, it, a, rmin, rmax, omp_get_wtime() - tk);
                fflush(stdout);
            }
            if (rmin > 1.000025 && it >= min_sweeps[k]) break;
            if (k >= 22 && it >= 15 && rmax < 1.00004) {
                cur_num -= 5000;
                a = (double)cur_num / 10000000.0;
                printf("  [k=%2d] Adaptive back-off: rmax=%.7f < 1.00004 => new target a=%.7f\n", k, rmax, a);
                fflush(stdout);
            }
        }
        printf("k=%2d (N=%11llu, peak=%.1f GiB): a=%.7f rmin=%.7f rmax=%.7f [%.2fs]\n",
               k, (unsigned long long)N, (double)N * 8.0 / (1024.0*1024.0*1024.0),
               a, rmin, rmax, omp_get_wtime() - tk);
        fflush(stdout);

        free(nxt);
        if (k == max_k || k >= 21) {
            if (!certify_exact_inplace(k, cur_num, 10000000L, cur, nthreads)) {
                fprintf(stderr, "Certification failed at k=%d\n", k);
                free(cur);
                return 1;
            }
        }
        h = cur;
        prev_N = N;
    }
    free(h);
    return 0;
}
