#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <gmp.h>
#include <omp.h>

/*
 * Iterated Terras 2-adic Multi-Sequence Meet-in-the-Middle Prefix Ladder Engine:
 *   - Exact unpruned MITM r = 5 (<= 9 parity runs)
 *   - Exact unpruned MITM r = 4 (<= 7 parity runs)
 *   - Exact unpruned MITM r = 3 (<= 5 parity runs)
 *   - Exact unpruned linear-time div3 + rolling-register r = 2 (<= 3 parity runs)
 * Zero pruning, zero false negatives, zero false positives (every hit verified
 * in exact multi-precision GMP arithmetic).
 */

static inline uint64_t get_bits_limbs(const uint64_t *limbs, size_t nlimbs, int start_bit, int width) {
    if (width <= 0 || start_bit >= (int)(nlimbs * 64) || start_bit + width <= 0) return 0ULL;
    uint64_t mask = (width == 64) ? ~0ULL : ((1ULL << width) - 1ULL);
    if (start_bit < 0) {
        int shift = -start_bit;
        int take = width - shift;
        if (take <= 0) return 0ULL;
        uint64_t lo = (nlimbs > 0) ? limbs[0] : 0ULL;
        uint64_t take_mask = (take == 64) ? ~0ULL : ((1ULL << take) - 1ULL);
        return (lo & take_mask) << shift;
    }
    size_t wi = (size_t)(start_bit >> 6);
    int bi = start_bit & 63;
    uint64_t v = (wi < nlimbs) ? (limbs[wi] >> bi) : 0ULL;
    if (bi + width > 64 && wi + 1 < nlimbs) {
        v |= limbs[wi + 1] << (64 - bi);
    }
    return v & mask;
}

static inline uint64_t hash64(uint64_t x) {
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebULL;
    x ^= x >> 31;
    return x;
}

/* Exact linear-time division by 3 modulo 2^{64 * nlimbs}: out = x * 3^{-1} mod 2^{64*nlimbs} */
static inline void div3_mod_limbs(uint64_t *x, size_t nlimbs) {
    uint64_t carry = 0ULL;
    for (size_t i = 0; i < nlimbs; i++) {
        uint64_t xi = x[i];
        uint64_t diff = xi - carry;
        uint64_t yi = diff * 0xaaaaaaaaaaaaaaabULL;
        __uint128_t prod = (__uint128_t)yi * 3ULL + carry;
        x[i] = yi;
        carry = (uint64_t)(prod >> 64);
    }
}

/* Exact multiply by 2 mod 2^M in place */
static inline void shl1_modM_limbs(uint64_t *x, size_t nlimbs, int M) {
    uint64_t carry = 0ULL;
    for (size_t i = 0; i < nlimbs; i++) {
        uint64_t nxt = x[i] >> 63;
        x[i] = (x[i] << 1) | carry;
        carry = nxt;
    }
    int rem = M & 63;
    if (rem) x[nlimbs - 1] &= (1ULL << rem) - 1ULL;
}

/* Exact sub 1 mod 2^M: out = (in - 1) mod 2^M */
static inline void sub1_modM_limbs(uint64_t *out, const uint64_t *in, size_t nlimbs, int M) {
    uint64_t borrow = 1ULL;
    for (size_t i = 0; i < nlimbs; i++) {
        uint64_t v = in[i];
        out[i] = v - borrow;
        borrow = (v < borrow) ? 1ULL : 0ULL;
    }
    int rem = M & 63;
    if (rem) out[nlimbs - 1] &= (1ULL << rem) - 1ULL;
}

/* Compare ((C << l0) mod 2^B) vs (A mod 2^B) from MSB down. Returns -1, 0, +1. */
static int cmp_shifted_lo(const uint64_t *C, size_t nlimbs, const uint64_t *A, int l0, int B) {
    int pos = B;
    while (pos > 0) {
        int w = (pos >= 60) ? 60 : pos;
        pos -= w;
        uint64_t sc = get_bits_limbs(C, nlimbs, pos - l0, w);
        uint64_t ac = get_bits_limbs(A, nlimbs, pos, w);
        if (sc != ac) return (sc < ac) ? -1 : 1;
    }
    return 0;
}

/* Check if (A - (C << l0)) mod 2^M < 2^B using exact full-precision limb comparison */
static inline int exact_check_r2(const uint64_t *C, const uint64_t *A, size_t nlimbs, int l0, int B, int W, uint64_t A_hi) {
    uint64_t wmask = (W == 64) ? ~0ULL : ((1ULL << W) - 1ULL);
    uint64_t s_hi = get_bits_limbs(C, nlimbs, B - l0, W);
    uint64_t t0 = A_hi;
    uint64_t t1 = (A_hi - 1ULL) & wmask;
    if (s_hi != t0 && s_hi != t1) return 0;
    int cmp = cmp_shifted_lo(C, nlimbs, A, l0, B);
    if (s_hi == t0 && cmp <= 0) return 1;
    if (s_hi == t1 && cmp > 0) return 1;
    return 0;
}

/* Fast exact unpruned r = 2 counter (linear-time div3_mod + rolling 128-bit window). */
static long long count_hits_r2_turbo(int B, int M, int nthreads) {
    int W = M - B;
    if (W <= 0 || W > 58) { fprintf(stderr, "r2 W=%d unsupported\n", W); exit(1); }
    uint64_t wmask = (1ULL << W) - 1ULL;
    size_t nlimbs = (size_t)((M + 63) / 64);

    mpz_t modM, three, inv3;
    mpz_inits(modM, three, inv3, NULL);
    mpz_set_ui(modM, 1); mpz_mul_2exp(modM, modM, M);
    mpz_set_ui(three, 3); mpz_invert(inv3, three, modM);

    long long total_hits = 0;

    #pragma omp parallel num_threads(nthreads) reduction(+:total_hits)
    {
        int nblocks = nthreads * 24;
        if (nblocks > M - 1) nblocks = M - 1;

        uint64_t *C = (uint64_t *)calloc(nlimbs + 2, sizeof(uint64_t));
        uint64_t *A = (uint64_t *)calloc(nlimbs + 2, sizeof(uint64_t));
        mpz_t tmp; mpz_init(tmp);

        #pragma omp for schedule(dynamic, 1)
        for (int blk = 0; blk < nblocks; blk++) {
            int k_start = 1 + (int)(((long long)(M - 1) * blk) / nblocks);
            int k_end   = 1 + (int)(((long long)(M - 1) * (blk + 1)) / nblocks);
            if (k_start >= k_end) continue;

            /* Compute P[k_start] = 2^{k_start} * 3^{-k_start} mod 2^M once per block */
            mpz_powm_ui(tmp, inv3, (unsigned long)k_start, modM);
            mpz_mul_2exp(tmp, tmp, k_start);
            mpz_fdiv_r_2exp(tmp, tmp, M);
            memset(C, 0, (nlimbs + 2) * sizeof(uint64_t));
            size_t cnt = 0;
            mpz_export(C, &cnt, -1, sizeof(uint64_t), 0, 0, tmp);

            for (int k0 = k_start; k0 < k_end; k0++) {
                /* t = 2: A = (C - 1) mod 2^M */
                sub1_modM_limbs(A, C, nlimbs, M);
                uint64_t A_hi = get_bits_limbs(A, nlimbs, B, W);
                if (A_hi == 0ULL) total_hits++;

                /* t = 3: scan l0 in [1, M - k0 - 1] */
                uint64_t t1 = (A_hi - 1ULL) & wmask;
                int max_l0 = M - k0 - 1;
                int split_l0 = (max_l0 < B) ? max_l0 : B;

                int pos_lo = B - split_l0;
                int pos_hi = B - 1;
                if (pos_lo <= pos_hi) {
                    int wi_start = pos_lo >> 6;
                    int wi_end   = pos_hi >> 6;
                    for (int wi = wi_start; wi <= wi_end; wi++) {
                        int b_start = (wi == wi_start) ? (pos_lo & 63) : 0;
                        int b_end   = (wi == wi_end)   ? (pos_hi & 63) : 63;
                        __uint128_t reg = ((__uint128_t)C[wi + 1] << 64) | C[wi];
                        reg >>= b_start;
                        for (int bi = b_start; bi <= b_end; bi++) {
                            uint64_t s_hi = (uint64_t)reg & wmask;
                            if (__builtin_expect(((s_hi - t1) & wmask) <= 1ULL, 0)) {
                                int l0 = B - ((wi << 6) + bi);
                                if (exact_check_r2(C, A, nlimbs, l0, B, W, A_hi)) total_hits++;
                            }
                            reg >>= 1;
                        }
                    }
                }
                for (int l0 = split_l0 + 1; l0 <= max_l0; l0++) {
                    if (exact_check_r2(C, A, nlimbs, l0, B, W, A_hi)) total_hits++;
                }

                /* Advance C = P[k0 + 1] = 2 * C * 3^{-1} mod 2^M in O(nlimbs) */
                if (k0 + 1 < k_end) {
                    div3_mod_limbs(C, nlimbs);
                    shl1_modM_limbs(C, nlimbs, M);
                }
            }
        }
        mpz_clear(tmp);
        free(A);
        free(C);
    }
    mpz_clears(modM, three, inv3, NULL);
    return total_hits;
}

/* ==================== PRECOMP & MITM FOR r = 3, 4, 5 ==================== */
typedef struct {
    int M;
    size_t nlimbs;
    uint64_t *P_limbs;
    mpz_t *P_mpz;
    mpz_t modM;
    mpz_t pow2B;
} PrecompP;

static void precomp_init(PrecompP *pc, int B, int M) {
    pc->M = M;
    pc->nlimbs = (size_t)((M + 63) / 64);
    pc->P_limbs = (uint64_t *)calloc((size_t)(M + 1) * pc->nlimbs, sizeof(uint64_t));
    pc->P_mpz   = (mpz_t *)malloc((size_t)(M + 1) * sizeof(mpz_t));
    mpz_init(pc->modM); mpz_set_ui(pc->modM, 1); mpz_mul_2exp(pc->modM, pc->modM, M);
    mpz_init(pc->pow2B); mpz_set_ui(pc->pow2B, 1); mpz_mul_2exp(pc->pow2B, pc->pow2B, B);

    uint64_t *cur = (uint64_t *)calloc(pc->nlimbs, sizeof(uint64_t));
    cur[0] = 1ULL;
    for (int k = 0; k <= M; k++) {
        memcpy(pc->P_limbs + (size_t)k * pc->nlimbs, cur, pc->nlimbs * sizeof(uint64_t));
        mpz_init(pc->P_mpz[k]);
        mpz_import(pc->P_mpz[k], pc->nlimbs, -1, sizeof(uint64_t), 0, 0, cur);
        if (k < M) {
            div3_mod_limbs(cur, pc->nlimbs);
            shl1_modM_limbs(cur, pc->nlimbs, M);
        }
    }
    free(cur);
}

static void precomp_clear(PrecompP *pc) {
    for (int k = 0; k <= pc->M; k++) mpz_clear(pc->P_mpz[k]);
    free(pc->P_mpz);
    free(pc->P_limbs);
    mpz_clear(pc->modM);
    mpz_clear(pc->pow2B);
}

static inline int check_exact_t2(const PrecompP *pc, int k0, mpz_t tmp) {
    mpz_sub_ui(tmp, pc->P_mpz[k0], 1);
    mpz_fdiv_r_2exp(tmp, tmp, pc->M);
    return (mpz_cmp(tmp, pc->pow2B) < 0);
}
static inline int check_exact_t3(const PrecompP *pc, int K1, int S1, mpz_t tmp, mpz_t s) {
    mpz_mul_2exp(s, pc->P_mpz[K1], S1);
    mpz_sub(tmp, pc->P_mpz[K1], s);
    mpz_sub_ui(tmp, tmp, 1);
    mpz_fdiv_r_2exp(tmp, tmp, pc->M);
    return (mpz_cmp(tmp, pc->pow2B) < 0);
}
static inline int check_exact_t45(const PrecompP *pc, int K1, int K2, int S1, int S2, mpz_t acc, mpz_t t) {
    mpz_sub_ui(acc, pc->P_mpz[K1], 1);
    mpz_mul_2exp(t, pc->P_mpz[K1], S1); mpz_sub(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K2], S1); mpz_add(acc, acc, t);
    if (S2 < pc->M) { mpz_mul_2exp(t, pc->P_mpz[K2], S2); mpz_sub(acc, acc, t); }
    mpz_fdiv_r_2exp(acc, acc, pc->M);
    return (mpz_cmp(acc, pc->pow2B) < 0);
}
static inline int check_exact_t67(const PrecompP *pc, int K1, int K2, int K3, int S1, int S2, int S3, mpz_t acc, mpz_t t) {
    mpz_sub_ui(acc, pc->P_mpz[K1], 1);
    mpz_mul_2exp(t, pc->P_mpz[K1], S1); mpz_sub(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K2], S1); mpz_add(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K2], S2); mpz_sub(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K3], S2); mpz_add(acc, acc, t);
    if (S3 < pc->M) { mpz_mul_2exp(t, pc->P_mpz[K3], S3); mpz_sub(acc, acc, t); }
    mpz_fdiv_r_2exp(acc, acc, pc->M);
    return (mpz_cmp(acc, pc->pow2B) < 0);
}
static inline int check_exact_t89(const PrecompP *pc, int K1, int K2, int K3, int K4,
                                  int S1, int S2, int S3, int S4, mpz_t acc, mpz_t t) {
    mpz_sub_ui(acc, pc->P_mpz[K1], 1);
    mpz_mul_2exp(t, pc->P_mpz[K1], S1); mpz_sub(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K2], S1); mpz_add(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K2], S2); mpz_sub(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K3], S2); mpz_add(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K3], S3); mpz_sub(acc, acc, t);
    mpz_mul_2exp(t, pc->P_mpz[K4], S3); mpz_add(acc, acc, t);
    if (S4 < pc->M) { mpz_mul_2exp(t, pc->P_mpz[K4], S4); mpz_sub(acc, acc, t); }
    mpz_fdiv_r_2exp(acc, acc, pc->M);
    return (mpz_cmp(acc, pc->pow2B) < 0);
}

typedef struct {
    uint64_t key;
    int32_t a, b, c;
} HashEntry3;

typedef struct {
    uint64_t mask;
    uint32_t *head;
    uint32_t *next;
    HashEntry3 *entries;
    uint32_t cap;
    uint32_t count;
} KeyTable;

static void kt_init(KeyTable *kt, uint64_t nbuckets, uint32_t cap) {
    kt->mask = nbuckets - 1ULL;
    kt->head = (uint32_t *)malloc(nbuckets * sizeof(uint32_t));
    memset(kt->head, 0xFF, nbuckets * sizeof(uint32_t));
    kt->next = (uint32_t *)malloc(cap * sizeof(uint32_t));
    kt->entries = (HashEntry3 *)malloc(cap * sizeof(HashEntry3));
    kt->cap = cap;
    kt->count = 0;
}
static void kt_reset(KeyTable *kt, uint32_t *used_buckets, uint32_t n_used) {
    for (uint32_t i = 0; i < n_used; i++) kt->head[used_buckets[i]] = 0xFFFFFFFFU;
    kt->count = 0;
}
static void kt_clear(KeyTable *kt) { free(kt->head); free(kt->next); free(kt->entries); }

static uint64_t *build_T_table(const PrecompP *pc, int B, int nthreads, int *out_Wf) {
    int M = pc->M;
    int Bf = (M - B > 48) ? (M - 48) : B;
    int Wf = M - Bf;
    int q = Bf - 8;
    *out_Wf = Wf;
    uint64_t *T = (uint64_t *)malloc((size_t)(M + 1) * (size_t)(M + 1) * sizeof(uint64_t));
    #pragma omp parallel for num_threads(nthreads) schedule(static)
    for (int K = 1; K < M; K++) {
        const uint64_t *pk = pc->P_limbs + (size_t)K * pc->nlimbs;
        uint64_t *row = T + (size_t)K * (size_t)(M + 1);
        for (int s = 0; s < M; s++) row[s] = get_bits_limbs(pk, pc->nlimbs, q - s, Wf + 8);
        row[M] = 0ULL;
    }
    return T;
}

static long long count_hits_t23_precomp(const PrecompP *pc, int B) {
    int M = pc->M;
    int Bf = (M - B > 48) ? (M - 48) : B;
    int Wf = M - Bf;
    int q = Bf - 8;
    int use_filt = (q >= 0 && Wf >= 4);
    uint64_t maskW8 = use_filt ? ((1ULL << (Wf + 8)) - 1ULL) : 0;
    long long hits = 0;
    mpz_t tmp, s; mpz_inits(tmp, s, NULL);
    for (int K1 = 1; K1 < M; K1++) {
        if (check_exact_t2(pc, K1, tmp)) hits++;
        const uint64_t *pk = pc->P_limbs + (size_t)K1 * pc->nlimbs;
        uint64_t h0 = use_filt ? get_bits_limbs(pk, pc->nlimbs, q, Wf + 8) : 0;
        for (int S1 = 1; K1 + S1 < M; S1++) {
            if (use_filt) {
                uint64_t h1 = get_bits_limbs(pk, pc->nlimbs, q - S1, Wf + 8);
                if (((h0 - h1 + 2ULL) & maskW8) >= 260ULL) continue;
            }
            if (check_exact_t3(pc, K1, S1, tmp, s)) hits++;
        }
    }
    mpz_clears(tmp, s, NULL);
    return hits;
}

static long long count_hits_t45_mitm(const PrecompP *pc, const uint64_t *T, int Wf, int nthreads) {
    int M = pc->M;
    uint64_t maskW8 = (1ULL << (Wf + 8)) - 1ULL;
    uint64_t maskKey = (1ULL << (Wf - 1)) - 1ULL;
    const uint32_t BLOOM_BITS = 1U << 21;
    const uint32_t BLOOM_MASK = BLOOM_BITS - 1U;
    uint64_t HT_BUCKETS = 1ULL << 16;
    while (HT_BUCKETS < (1ULL << 20) && HT_BUCKETS < (uint64_t)(4 * M)) HT_BUCKETS <<= 1;

    long long total_hits = 0;
    #pragma omp parallel num_threads(nthreads) reduction(+:total_hits)
    {
        uint64_t *bloom = (uint64_t *)calloc(BLOOM_BITS >> 6, sizeof(uint64_t));
        uint32_t *used_words = (uint32_t *)malloc((size_t)(2 * M + 4) * sizeof(uint32_t));
        KeyTable kt; kt_init(&kt, HT_BUCKETS, (uint32_t)(2 * M + 4));
        uint32_t *used_bkt = (uint32_t *)malloc((size_t)(2 * M + 4) * sizeof(uint32_t));
        mpz_t acc, t; mpz_inits(acc, t, NULL);

        #pragma omp for schedule(dynamic, 4)
        for (int S1 = 1; S1 <= M - 3; S1++) {
            uint32_t nuw = 0, nub = 0;
            int maxK1 = M - S1 - 2;
            for (int K1 = 1; K1 <= maxK1; K1++) {
                const uint64_t *r1 = T + (size_t)K1 * (size_t)(M + 1);
                uint64_t uh = ((r1[0] - r1[S1] + 2ULL) & maskW8) >> 9;
                for (int d = 0; d < 2; d++) {
                    uint64_t key = (0ULL - uh - (uint64_t)d) & maskKey;
                    uint64_t h = hash64(key);
                    uint32_t bit = (uint32_t)h & BLOOM_MASK;
                    uint32_t widx = bit >> 6;
                    if (bloom[widx] == 0ULL) used_words[nuw++] = widx;
                    bloom[widx] |= 1ULL << (bit & 63U);
                    uint32_t bkt = (uint32_t)(h & kt.mask);
                    if (kt.head[bkt] == 0xFFFFFFFFU) used_bkt[nub++] = bkt;
                    uint32_t eid = kt.count++;
                    kt.entries[eid].key = key; kt.entries[eid].a = K1;
                    kt.next[eid] = kt.head[bkt]; kt.head[bkt] = eid;
                }
            }
            int maxK2 = M - S1 - 1;
            for (int K2 = 2; K2 <= maxK2; K2++) {
                const uint64_t *r2 = T + (size_t)K2 * (size_t)(M + 1);
                uint64_t t_s1 = r2[S1];
                int maxS2 = M - K2 - 1;
                /* t = 4 */
                {
                    uint64_t key = (t_s1 & maskW8) >> 9;
                    uint64_t h = hash64(key);
                    uint32_t bit = (uint32_t)h & BLOOM_MASK;
                    if (__builtin_expect((bloom[bit >> 6] >> (bit & 63U)) & 1ULL, 0)) {
                        uint32_t bkt = (uint32_t)(h & kt.mask);
                        for (uint32_t e = kt.head[bkt]; e != 0xFFFFFFFFU; e = kt.next[e]) {
                            if (kt.entries[e].key == key && kt.entries[e].a < K2)
                                if (check_exact_t45(pc, kt.entries[e].a, K2, S1, M, acc, t)) total_hits++;
                        }
                    }
                }
                /* t = 5 */
                for (int S2 = S1 + 1; S2 <= maxS2; S2++) {
                    uint64_t key = ((t_s1 - r2[S2]) & maskW8) >> 9;
                    uint64_t h = hash64(key);
                    uint32_t bit = (uint32_t)h & BLOOM_MASK;
                    if (__builtin_expect((bloom[bit >> 6] >> (bit & 63U)) & 1ULL, 0)) {
                        uint32_t bkt = (uint32_t)(h & kt.mask);
                        for (uint32_t e = kt.head[bkt]; e != 0xFFFFFFFFU; e = kt.next[e]) {
                            if (kt.entries[e].key == key && kt.entries[e].a < K2)
                                if (check_exact_t45(pc, kt.entries[e].a, K2, S1, S2, acc, t)) total_hits++;
                        }
                    }
                }
            }
            for (uint32_t i = 0; i < nuw; i++) bloom[used_words[i]] = 0ULL;
            kt_reset(&kt, used_bkt, nub);
        }
        mpz_clears(acc, t, NULL); kt_clear(&kt);
        free(used_bkt); free(used_words); free(bloom);
    }
    return total_hits;
}

static long long count_hits_t67_mitm(const PrecompP *pc, const uint64_t *T, int Wf, int nthreads) {
    int M = pc->M;
    uint64_t maskW8 = (1ULL << (Wf + 8)) - 1ULL;
    uint64_t maskKey = (1ULL << (Wf - 1)) - 1ULL;
    uint32_t max_right = (uint32_t)((size_t)M * (size_t)M + 2 * (size_t)M + 16);
    uint32_t BLOOM_BITS = 1U << 20;
    while (BLOOM_BITS < (1U << 25) && (uint64_t)BLOOM_BITS < 16ULL * max_right) BLOOM_BITS <<= 1;
    uint32_t BLOOM_MASK = BLOOM_BITS - 1U;
    uint64_t HT_BUCKETS = 1ULL << 16;
    while (HT_BUCKETS < (1ULL << 22) && HT_BUCKETS < (uint64_t)max_right) HT_BUCKETS <<= 1;

    long long total_hits = 0;
    #pragma omp parallel num_threads(nthreads) reduction(+:total_hits)
    {
        uint64_t *bloom1 = (uint64_t *)calloc(BLOOM_BITS >> 6, sizeof(uint64_t));
        uint64_t *bloom2 = (uint64_t *)calloc(BLOOM_BITS >> 6, sizeof(uint64_t));
        KeyTable kt; kt_init(&kt, HT_BUCKETS, max_right + 16);
        uint32_t *used_bkt = (uint32_t *)malloc((size_t)(max_right + 16) * sizeof(uint32_t));
        uint64_t *U_arr = (uint64_t *)malloc((size_t)(M + 1) * sizeof(uint64_t));
        mpz_t acc, t; mpz_inits(acc, t, NULL);

        #pragma omp for schedule(dynamic, 1)
        for (int S2 = 2; S2 <= M - 4; S2++) {
            memset(bloom1, 0, (BLOOM_BITS >> 6) * sizeof(uint64_t));
            memset(bloom2, 0, (BLOOM_BITS >> 6) * sizeof(uint64_t));
            uint32_t nub = 0;
            int maxK3 = M - S2 - 1;
            for (int K3 = 3; K3 <= maxK3; K3++) {
                const uint64_t *r3 = T + (size_t)K3 * (size_t)(M + 1);
                uint64_t t_s2 = r3[S2];
                int maxS3 = M - K3 - 1;
                for (int pass = 0; pass <= (maxS3 - S2); pass++) {
                    int S3 = (pass == 0) ? M : (S2 + pass);
                    uint64_t bh = ((t_s2 - r3[S3] + 3ULL) & maskW8) >> 9;
                    for (int d = 0; d < 2; d++) {
                        uint64_t key = (0ULL - bh - (uint64_t)d) & maskKey;
                        uint64_t h1 = hash64(key);
                        uint64_t h2 = hash64(key ^ 0x9e3779b97f4a7c15ULL);
                        uint32_t b1 = (uint32_t)h1 & BLOOM_MASK;
                        uint32_t b2 = (uint32_t)h2 & BLOOM_MASK;
                        bloom1[b1 >> 6] |= 1ULL << (b1 & 63U);
                        bloom2[b2 >> 6] |= 1ULL << (b2 & 63U);
                        uint32_t bkt = (uint32_t)(h1 & kt.mask);
                        if (kt.head[bkt] == 0xFFFFFFFFU) used_bkt[nub++] = bkt;
                        uint32_t eid = kt.count++;
                        kt.entries[eid].key = key; kt.entries[eid].a = K3; kt.entries[eid].b = S3;
                        kt.next[eid] = kt.head[bkt]; kt.head[bkt] = eid;
                    }
                }
            }
            int maxK2 = maxK3 - 1;
            for (int S1 = 1; S1 < S2; S1++) {
                for (int K1 = 1; K1 < maxK2; K1++) {
                    const uint64_t *r1 = T + (size_t)K1 * (size_t)(M + 1);
                    U_arr[K1] = (r1[0] - r1[S1]) & maskW8;
                }
                for (int K2 = 2; K2 <= maxK2; K2++) {
                    const uint64_t *r2 = T + (size_t)K2 * (size_t)(M + 1);
                    uint64_t C = (r2[S1] - r2[S2]) & maskW8;
                    for (int K1 = 1; K1 < K2; K1++) {
                        uint64_t key = ((U_arr[K1] + C) & maskW8) >> 9;
                        uint64_t h1 = hash64(key);
                        uint32_t b1 = (uint32_t)h1 & BLOOM_MASK;
                        if (__builtin_expect((bloom1[b1 >> 6] >> (b1 & 63U)) & 1ULL, 0)) {
                            uint64_t h2 = hash64(key ^ 0x9e3779b97f4a7c15ULL);
                            uint32_t b2 = (uint32_t)h2 & BLOOM_MASK;
                            if (__builtin_expect((bloom2[b2 >> 6] >> (b2 & 63U)) & 1ULL, 0)) {
                                uint32_t bkt = (uint32_t)(h1 & kt.mask);
                                for (uint32_t e = kt.head[bkt]; e != 0xFFFFFFFFU; e = kt.next[e]) {
                                    if (kt.entries[e].key == key && K2 < kt.entries[e].a)
                                        if (check_exact_t67(pc, K1, K2, kt.entries[e].a, S1, S2, kt.entries[e].b, acc, t))
                                            total_hits++;
                                }
                            }
                        }
                    }
                }
            }
            kt_reset(&kt, used_bkt, nub);
        }
        mpz_clears(acc, t, NULL); free(U_arr); free(used_bkt);
        kt_clear(&kt); free(bloom2); free(bloom1);
    }
    return total_hits;
}

/* MITM exact count for t = 8, 9 (r = 5 core).
 * Splits at S2 in [2, M - 6]:
 *   Left side (build table, O(M^3)): A(K1, K2, S1) = T[K1][0] - T[K1][S1] + T[K2][S1] - T[K2][S2].
 *   Right side (probe, O(M^4)): B(K3, K4, S3, S4) = (T[K3][S2] - T[K3][S3]) + (T[K4][S3] - T[K4][S4]).
 *   Total truncation error in (-4*2^q - 1, +4*2^q), ensuring zero false negatives.
 */
static long long count_hits_t89_mitm(const PrecompP *pc, const uint64_t *T, int Wf, int nthreads) {
    int M = pc->M;
    uint64_t maskW8 = (1ULL << (Wf + 8)) - 1ULL;
    uint64_t maskKey = (1ULL << (Wf - 1)) - 1ULL;

    uint64_t max_left_est = (uint64_t)M * (uint64_t)M * (uint64_t)M / 4ULL + 1024ULL;
    uint32_t BLOOM_BITS = 1U << 22;
    while (BLOOM_BITS < (1U << 28) && (uint64_t)BLOOM_BITS < 16ULL * max_left_est) BLOOM_BITS <<= 1;
    uint32_t BLOOM_MASK = BLOOM_BITS - 1U;
    uint64_t HT_BUCKETS = 1ULL << 18;
    while (HT_BUCKETS < (1ULL << 25) && HT_BUCKETS < max_left_est) HT_BUCKETS <<= 1;

    uint64_t *bloom1 = (uint64_t *)calloc(BLOOM_BITS >> 6, sizeof(uint64_t));
    uint64_t *bloom2 = (uint64_t *)calloc(BLOOM_BITS >> 6, sizeof(uint64_t));
    KeyTable kt;
    kt_init(&kt, HT_BUCKETS, (uint32_t)max_left_est);
    uint32_t *used_bkt = (uint32_t *)malloc((size_t)max_left_est * sizeof(uint32_t));
    uint64_t *U_arr = (uint64_t *)malloc((size_t)(M + 1) * sizeof(uint64_t));

    long long total_hits = 0;

    for (int S2 = 2; S2 <= M - 6; S2++) {
        memset(bloom1, 0, (BLOOM_BITS >> 6) * sizeof(uint64_t));
        memset(bloom2, 0, (BLOOM_BITS >> 6) * sizeof(uint64_t));
        uint32_t nub = 0;

        int maxK2 = M - S2 - 4;
        if (maxK2 < 2) continue;

        /* Build left table (O(M^3) per S2) */
        for (int S1 = 1; S1 < S2; S1++) {
            for (int K1 = 1; K1 < maxK2; K1++) {
                const uint64_t *r1 = T + (size_t)K1 * (size_t)(M + 1);
                U_arr[K1] = (r1[0] - r1[S1] + 4ULL) & maskW8;
            }
            for (int K2 = 2; K2 <= maxK2; K2++) {
                const uint64_t *r2 = T + (size_t)K2 * (size_t)(M + 1);
                uint64_t C = (r2[S1] - r2[S2]) & maskW8;
                for (int K1 = 1; K1 < K2; K1++) {
                    uint64_t ah = ((U_arr[K1] + C) & maskW8) >> 9;
                    for (int d = 0; d < 2; d++) {
                        uint64_t key = (0ULL - ah - (uint64_t)d) & maskKey;
                        uint64_t h1 = hash64(key);
                        uint64_t h2 = hash64(key ^ 0x9e3779b97f4a7c15ULL);
                        uint32_t b1 = (uint32_t)h1 & BLOOM_MASK;
                        uint32_t b2 = (uint32_t)h2 & BLOOM_MASK;
                        bloom1[b1 >> 6] |= 1ULL << (b1 & 63U);
                        bloom2[b2 >> 6] |= 1ULL << (b2 & 63U);
                        uint32_t bkt = (uint32_t)(h1 & kt.mask);
                        if (kt.head[bkt] == 0xFFFFFFFFU) used_bkt[nub++] = bkt;
                        uint32_t eid = kt.count++;
                        kt.entries[eid].key = key;
                        kt.entries[eid].a = K1;
                        kt.entries[eid].b = K2;
                        kt.entries[eid].c = S1;
                        kt.next[eid] = kt.head[bkt];
                        kt.head[bkt] = eid;
                    }
                }
            }
        }

        /* Probe right side in parallel over S3 in [S2 + 1, M - 5] */
        #pragma omp parallel num_threads(nthreads) reduction(+:total_hits)
        {
            mpz_t acc, t; mpz_inits(acc, t, NULL);
            #pragma omp for schedule(dynamic, 1)
            for (int S3 = S2 + 1; S3 <= M - 5; S3++) {
                int maxK4 = M - S3 - 1;
                for (int K3 = 3; K3 < maxK4; K3++) {
                    const uint64_t *r3 = T + (size_t)K3 * (size_t)(M + 1);
                    uint64_t D = (r3[S2] - r3[S3]) & maskW8;
                    for (int K4 = K3 + 1; K4 <= maxK4; K4++) {
                        const uint64_t *r4 = T + (size_t)K4 * (size_t)(M + 1);
                        uint64_t base = (D + r4[S3]) & maskW8;
                        int maxS4 = M - K4 - 1;
                        for (int pass = 0; pass <= (maxS4 - S3); pass++) {
                            int S4 = (pass == 0) ? M : (S3 + pass);
                            uint64_t key = ((base - r4[S4]) & maskW8) >> 9;
                            uint64_t h1 = hash64(key);
                            uint32_t b1 = (uint32_t)h1 & BLOOM_MASK;
                            if (__builtin_expect((bloom1[b1 >> 6] >> (b1 & 63U)) & 1ULL, 0)) {
                                uint64_t h2 = hash64(key ^ 0x9e3779b97f4a7c15ULL);
                                uint32_t b2 = (uint32_t)h2 & BLOOM_MASK;
                                if (__builtin_expect((bloom2[b2 >> 6] >> (b2 & 63U)) & 1ULL, 0)) {
                                    uint32_t bkt = (uint32_t)(h1 & kt.mask);
                                    for (uint32_t e = kt.head[bkt]; e != 0xFFFFFFFFU; e = kt.next[e]) {
                                        if (kt.entries[e].key == key && kt.entries[e].b < K3) {
                                            if (check_exact_t89(pc, kt.entries[e].a, kt.entries[e].b, K3, K4,
                                                                kt.entries[e].c, S2, S3, S4, acc, t))
                                                total_hits++;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            mpz_clears(acc, t, NULL);
        }

        kt_reset(&kt, used_bkt, nub);
    }

    free(U_arr); free(used_bkt); kt_clear(&kt); free(bloom2); free(bloom1);
    return total_hits;
}

static long long count_hits_exact(int r, int B, int M, int nthreads) {
    if (r == 2) return count_hits_r2_turbo(B, M, nthreads);
    PrecompP pc; precomp_init(&pc, B, M);
    int Wf = 0;
    uint64_t *T = build_T_table(&pc, B, nthreads, &Wf);
    long long h = count_hits_t23_precomp(&pc, B) + count_hits_t45_mitm(&pc, T, Wf, nthreads);
    if (r >= 4) h += count_hits_t67_mitm(&pc, T, Wf, nthreads);
    if (r >= 5) h += count_hits_t89_mitm(&pc, T, Wf, nthreads);
    free(T); precomp_clear(&pc);
    return h;
}

static int brute_max_Nr(int B, int r) {
    int maxN = 0; uint64_t best_x = 0, limit = 1ULL << B;
    for (uint64_t x0 = 1; x0 < limit; x0 += 2) {
        __uint128_t x = x0; int runs = 0, len = 0, prev_bit = -1;
        while (1) {
            int bit = (int)(x & 1U);
            if (bit != prev_bit) { runs++; if (runs > 2 * r - 1) break; prev_bit = bit; }
            len++;
            if (bit) x = (3 * x + 1) >> 1; else x >>= 1;
        }
        if (len > maxN) { maxN = len; best_x = x0; }
    }
    printf("  [BRUTE B=%2d r=%d] exact max N_%d = %d (at x=%llu) => exact zero-hit M = %d\n",
           B, r, r, maxN, (unsigned long long)best_x, maxN + 1);
    return maxN + 1;
}

int main(int argc, char **argv) {
    int nthreads = omp_get_max_threads();
    int mode = 0; /* 0 = ground-truth verification, 1 = compute full ladders (B0 = 81, 83, 89) */
    if (argc > 1) mode = atoi(argv[1]);
    if (argc > 2) nthreads = atoi(argv[2]);
    if (nthreads < 1) nthreads = 1;

    printf("=== Terras 2-adic Multi-Sequence Prefix Ladder Engine (mode=%d, threads=%d) ===\n", mode, nthreads);

    if (mode == 0) {
        /* 1. Brute-force verify r = 2, 3, 4, 5 at B = 16 and r = 5 at B = 18 */
        for (int r = 2; r <= 5; r++) {
            int m16 = brute_max_Nr(16, r);
            long long hp = count_hits_exact(r, 16, m16 - 1, nthreads);
            long long hz = count_hits_exact(r, 16, m16, nthreads);
            printf("    ENGINE r=%d B=16: hits(M=%d)=%lld, hits(M=%d)=%lld  %s\n",
                   r, m16 - 1, hp, m16, hz, (hp > 0 && hz == 0) ? "100% MATCH" : "MISMATCH");
            if (hp <= 0 || hz != 0) return 2;
        }
        int m18 = brute_max_Nr(18, 5);
        long long hp5 = count_hits_exact(5, 18, m18 - 1, nthreads);
        long long hz5 = count_hits_exact(5, 18, m18, nthreads);
        printf("    ENGINE r=5 B=18: hits(M=%d)=%lld, hits(M=%d)=%lld  %s\n",
               m18 - 1, hp5, m18, hz5, (hp5 > 0 && hz5 == 0) ? "100% MATCH" : "MISMATCH");
        if (hp5 <= 0 || hz5 != 0) return 2;

        /* 2. Cross-check fast r = 2 scanner at certified ladder checkpoints */
        int r2B[] = {354, 1454, 9264, 58584};
        int r2M[] = {372, 1475, 9292, 58617};
        for (int i = 0; i < 4; i++) {
            double t0 = omp_get_wtime();
            long long hp = count_hits_exact(2, r2B[i], r2M[i] - 1, nthreads);
            long long hz = count_hits_exact(2, r2B[i], r2M[i], nthreads);
            printf("    FAST r=2 B=%5d: hits(M=%5d)=%lld, hits(M=%5d)=%lld [%.3fs] %s\n",
                   r2B[i], r2M[i] - 1, hp, r2M[i], hz, omp_get_wtime() - t0,
                   (hp > 0 && hz == 0) ? "100% MATCH" : "MISMATCH");
            if (hp <= 0 || hz != 0) return 3;
        }
        printf("ALL VERIFICATION CHECKS PASSED.\n");
        return 0;
    }

    /* MODE 1: Compute certified prefix ladders for B0 in {81, 83, 89} */
    double delta = log2(3.0), d1 = delta - 1.0;
    int B_starts[3]   = {81, 83, 89};
    int r5_cap[3]     = {280, 180, 180};
    int r4_cap[3]     = {1600, 1100, 900};
    int r3_cap[3]     = {15000, 9000, 7000};
    int r2_cap[3]     = {900000, 300000, 200000};

    for (int si = 0; si < 3; si++) {
        int B = B_starts[si];
        int seqs = 0;
        double t0 = omp_get_wtime();
        printf("\n================ PREFIX LADDER B0 = %d ================\n", B);
        fflush(stdout);
        while (B <= r2_cap[si]) {
            int r;
            if (B <= r5_cap[si]) r = 5;
            else if (B <= r4_cap[si]) r = 4;
            else if (B <= r3_cap[si]) r = 3;
            else r = 2;

            double tstep = omp_get_wtime();
            int M_est;
            if (r == 5) M_est = B + (int)(8.0 * log2((double)B)) - 14;
            else if (r == 4) M_est = B + (int)(6.0 * log2((double)B)) - 8;
            else if (r == 3) M_est = B + (int)(4.0 * log2((double)B)) - 3;
            else M_est = B + (int)(2.0 * log2((double)B)) + 1;
            if (M_est <= B) M_est = B + 1;

            int M = M_est;
            long long h = count_hits_exact(r, B, M, nthreads);
            if (h > 0) {
                while (h > 0) { M++; h = count_hits_exact(r, B, M, nthreads); }
            } else {
                while (M - 1 > B && count_hits_exact(r, B, M - 1, nthreads) == 0) M--;
            }
            /* Exact v_next bound: B + (delta - 1)*(M - r) - r + r*eps (eps < 1e-21) */
            double u_next = (double)B + d1 * (double)(M - r) - (double)r + 1e-10;
            int B_next = (int)ceil(u_next);
            seqs += r;
            double u_class = pow(delta, (double)seqs) * (double)B_starts[si];
            double saved = log(u_class / u_next) / log(delta);
            printf("  STEP {%d, %d, %d, %d},  // seqs=%2d, M-B=%2d, saved=%.2f seqs [%.2fs, tot=%.1fs]\n",
                   r, B, M, B_next, seqs, M - B, saved, omp_get_wtime() - tstep, omp_get_wtime() - t0);
            fflush(stdout);
            B = B_next;
        }
    }
    return 0;
}
