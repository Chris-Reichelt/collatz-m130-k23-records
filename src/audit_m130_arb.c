#include <stdio.h>
#include <stdlib.h>
#include <flint/arb.h>
#include <flint/fmpz.h>

/*
 * Self-Contained 1024-Bit FLINT/Arb Auditor for Nonexistence of Nontrivial
 * Collatz m-Cycles with m <= 130 (m >= 131).
 *
 * Rigorously certifies:
 *   1. All 71 certified prefix-ladder transitions across 4 ladders (B0 = 75, 81, 83, 89).
 *   2. Exact continued-fraction convergents p_n / q_n of log_2(3) for n = 0..219
 *      generated directly in 2048-bit FLINT/Arb (with unique-integer floor certification).
 *   3. Complete exclusion across all 219 Lagrange convergent intervals [q_n, q_{n+1})
 *      up to q_219 ~ 5.143 * 10^109 (both with pigeonhole DP for m <= 130 and pure
 *      single-minimum for m <= 121).
 *   4. Unconditional asymptotic tail K >= q_219 via Laurent (2008) Corollary 2.
 *   5. Exact Eliahou-Barina (X0 = 2^71) minimum cycle length audit in 1024-bit Arb.
 */

typedef struct { int r, B, M, Bn; } Step;

static const Step lad81[] = {
    {5, 81, 120, 144}, {5, 144, 188, 247}, {5, 247, 298, 414},
    {4, 414, 459, 677}, {4, 677, 724, 1095}, {4, 1095, 1146, 1760},
    {3, 1760, 1800, 2809}, {3, 2809, 2851, 4472}, {3, 4472, 4518, 7111},
    {3, 7111, 7158, 11294}, {3, 11294, 11344, 17926},
    {2, 17926, 17952, 28425}, {2, 28425, 28454, 45067}, {2, 45067, 45098, 71445},
    {2, 71445, 71479, 113255}, {2, 113255, 113285, 179520}, {2, 179520, 179555, 284550},
    {2, 284550, 284585, 451019}, {2, 451019, 451055, 714867}, {2, 714867, 714906, 1133058}
};
static const Step lad83[] = {
    {5, 83, 122, 147}, {5, 147, 192, 252},
    {4, 252, 292, 417}, {4, 417, 460, 680}, {4, 680, 725, 1098}, {4, 1098, 1152, 1766},
    {3, 1766, 1806, 2818}, {3, 2818, 2860, 4487}, {3, 4487, 4531, 7133}, {3, 7133, 7180, 11329},
    {2, 11329, 11355, 17969}, {2, 17969, 17995, 28493}, {2, 28493, 28521, 45174},
    {2, 45174, 45204, 71614}, {2, 71614, 71645, 113521}, {2, 113521, 113558, 179946},
    {2, 179946, 179980, 285225}, {2, 285225, 285261, 452089}
};
static const Step lad89[] = {
    {5, 89, 128, 156}, {5, 156, 201, 266},
    {4, 266, 310, 441}, {4, 441, 486, 719}, {4, 719, 767, 1162},
    {3, 1162, 1197, 1858}, {3, 1858, 1896, 2963}, {3, 2963, 3008, 4718}, {3, 4718, 4762, 7499},
    {2, 7499, 7523, 11897}, {2, 11897, 11922, 18868}, {2, 18868, 18894, 29918},
    {2, 29918, 29948, 47434}, {2, 47434, 47465, 75197}, {2, 75197, 75232, 119202},
    {2, 119202, 119233, 188946}, {2, 188946, 188979, 299489}
};
static const Step lad75[] = {
    {3, 75, 101, 130}, {3, 130, 154, 216}, {3, 216, 244, 354},
    {2, 354, 372, 569}, {2, 569, 589, 911}, {2, 911, 933, 1454},
    {2, 1454, 1475, 2314}, {2, 2314, 2335, 3677}, {2, 3677, 3699, 5838},
    {2, 5838, 5861, 9264}, {2, 9264, 9292, 14697}, {2, 14697, 14724, 23307},
    {2, 23307, 23335, 36954}, {2, 36954, 36982, 58584}, {2, 58584, 58617, 92870},
    {2, 92870, 92901, 147211}
};

static const Step *LADS[4] = {lad75, lad81, lad83, lad89};
static const int LAD_LEN[4] = {16, 20, 18, 17};

static const slong PREC = 1024;
static const slong CF_PREC = 2048;
static arb_t LN2, LN3, DELTA, D1, X0, INV_X0, EPS_STEP, C_STEP, A_CONST;
static arb_t DELTA_POW[220];

static void classical_tail_arb(arb_t res, const arb_t u_start, int rem) {
    if (rem <= 0) { arb_zero(res); return; }
    arb_t t1, t2; arb_init(t1); arb_init(t2);
    arb_sub(t1, u_start, A_CONST, PREC);
    arb_sub_ui(t2, DELTA_POW[rem], 1, PREC);
    arb_mul(t1, t1, t2, PREC);
    arb_div(t1, t1, D1, PREC);
    arb_mul_ui(t2, A_CONST, (ulong)rem, PREC);
    arb_add(res, t1, t2, PREC);
    arb_clear(t1); arb_clear(t2);
}

static void K_chain_ub_arb(arb_t best, const arb_t u0_ub, int length) {
    if (length <= 0) { arb_zero(best); return; }
    if (length == 1) { arb_set(best, u0_ub); return; }
    classical_tail_arb(best, u0_ub, length);

    arb_t cand, cur_u, tail, B_arb;
    arb_init(cand); arb_init(cur_u); arb_init(tail); arb_init(B_arb);
    for (int li = 0; li < 4; li++) {
        for (int idx = 0; idx < LAD_LEN[li]; idx++) {
            arb_set_si(B_arb, LADS[li][idx].B);
            if (arb_le(u0_ub, B_arb)) {
                arb_zero(cand);
                int s_used = 0;
                arb_set_si(cur_u, LADS[li][idx].B);
                for (int j = idx; j < LAD_LEN[li]; j++) {
                    int r = LADS[li][j].r, M = LADS[li][j].M, Bn = LADS[li][j].Bn;
                    if (s_used + r <= length) {
                        arb_add_ui(cand, cand, (ulong)(M - r), PREC);
                        s_used += r;
                        arb_set_si(cur_u, Bn);
                    } else break;
                }
                classical_tail_arb(tail, cur_u, length - s_used);
                arb_add(cand, cand, tail, PREC);
                if (arb_lt(cand, best)) arb_set(best, cand);
                break;
            }
        }
    }
    arb_clear(cand); arb_clear(cur_u); arb_clear(tail); arb_clear(B_arb);
}

/* Generate and rigorously certify the first NCONV convergents p_n / q_n of log_2(3). */
static void generate_log2_3_convergents(int nconv, fmpz_t *P, fmpz_t *Q, arb_t *ABS_DIFF) {
    arb_t ln2_hi, ln3_hi, x, fl, frac, pa, qa, tmp;
    arb_init(ln2_hi); arb_init(ln3_hi); arb_init(x);
    arb_init(fl); arb_init(frac); arb_init(pa); arb_init(qa); arb_init(tmp);

    arb_const_log2(ln2_hi, CF_PREC);
    arb_set_ui(ln3_hi, 3);
    arb_log(ln3_hi, ln3_hi, CF_PREC);
    arb_div(x, ln3_hi, ln2_hi, CF_PREC);

    fmpz_t a, p_m2, p_m1, q_m2, q_m1;
    fmpz_init(a);
    fmpz_init_set_ui(p_m2, 0); fmpz_init_set_ui(p_m1, 1);
    fmpz_init_set_ui(q_m2, 1); fmpz_init_set_ui(q_m1, 0);

    for (int n = 0; n < nconv; n++) {
        arb_floor(fl, x, CF_PREC);
        if (!arb_get_unique_fmpz(a, fl)) {
            fprintf(stderr, "ERROR: non-unique partial quotient at n=%d (increase CF_PREC)\n", n);
            exit(1);
        }
        fmpz_init(P[n]); fmpz_init(Q[n]); arb_init(ABS_DIFF[n]);
        fmpz_mul(P[n], a, p_m1); fmpz_add(P[n], P[n], p_m2);
        fmpz_mul(Q[n], a, q_m1); fmpz_add(Q[n], Q[n], q_m2);

        arb_set_fmpz(pa, P[n]);
        arb_set_fmpz(qa, Q[n]);
        arb_mul(tmp, qa, DELTA, PREC);
        arb_sub(tmp, pa, tmp, PREC);
        arb_abs(ABS_DIFF[n], tmp);

        fmpz_set(p_m2, p_m1); fmpz_set(p_m1, P[n]);
        fmpz_set(q_m2, q_m1); fmpz_set(q_m1, Q[n]);

        arb_sub_fmpz(frac, x, a, CF_PREC);
        arb_inv(x, frac, CF_PREC);
    }

    fmpz_clear(a); fmpz_clear(p_m2); fmpz_clear(p_m1); fmpz_clear(q_m2); fmpz_clear(q_m1);
    arb_clear(ln2_hi); arb_clear(ln3_hi); arb_clear(x);
    arb_clear(fl); arb_clear(frac); arb_clear(pa); arb_clear(qa); arb_clear(tmp);
}

int main(void) {
    arb_init(LN2); arb_init(LN3); arb_init(DELTA); arb_init(D1);
    arb_init(X0); arb_init(INV_X0); arb_init(EPS_STEP); arb_init(C_STEP); arb_init(A_CONST);
    arb_const_log2(LN2, PREC);
    arb_set_ui(LN3, 3); arb_log(LN3, LN3, PREC);
    arb_div(DELTA, LN3, LN2, PREC);
    arb_sub_ui(D1, DELTA, 1, PREC);
    arb_set_ui(X0, 1); arb_mul_2exp_si(X0, X0, 71);
    arb_inv(INV_X0, X0, PREC);
    arb_mul(EPS_STEP, LN2, X0, PREC); arb_inv(EPS_STEP, EPS_STEP, PREC);
    arb_sub_ui(C_STEP, EPS_STEP, 1, PREC); arb_neg(C_STEP, C_STEP);
    arb_div(A_CONST, C_STEP, D1, PREC);

    arb_one(DELTA_POW[0]);
    for (int k = 1; k < 220; k++) {
        arb_init(DELTA_POW[k]);
        arb_mul(DELTA_POW[k], DELTA_POW[k - 1], DELTA, PREC);
    }

    int total_steps = 0;
    for (int li = 0; li < 4; li++) {
        for (int j = 0; j < LAD_LEN[li]; j++) {
            int r = LADS[li][j].r, B = LADS[li][j].B, M = LADS[li][j].M, Bn = LADS[li][j].Bn;
            arb_t u_rhs, Bn_arb, t1;
            arb_init(u_rhs); arb_init(Bn_arb); arb_init(t1);
            arb_mul_ui(t1, D1, (ulong)(M - r), PREC);
            arb_add_si(u_rhs, t1, B - r, PREC);
            arb_mul_ui(t1, EPS_STEP, (ulong)r, PREC);
            arb_add(u_rhs, u_rhs, t1, PREC);
            arb_set_si(Bn_arb, Bn);
            if (!arb_lt(u_rhs, Bn_arb)) {
                printf("ERROR: ladder %d step %d (B=%d M=%d Bn=%d) FAILED strict Arb check.\n", li, j, B, M, Bn);
                return 1;
            }
            if (j + 1 < LAD_LEN[li] && LADS[li][j + 1].B != Bn) {
                printf("ERROR: ladder %d discontinuity at step %d.\n", li, j);
                return 1;
            }
            total_steps++;
            arb_clear(u_rhs); arb_clear(Bn_arb); arb_clear(t1);
        }
    }
    printf("1. All %d ladder steps (4 ladders: B0 = 75, 81, 83, 89) strictly verified in 1024-bit Arb.\n", total_steps);

    const int NCONV = 220;
    fmpz_t P[220], Q[220];
    arb_t ABS_DIFF[220];
    generate_log2_3_convergents(NCONV, P, Q, ABS_DIFF);
    printf("2. Generated & certified %d convergents of log_2(3) in 2048-bit Arb (q_%d has ~%.1f decimal digits).\n",
           NCONV, NCONV - 1, fmpz_dlog(Q[NCONV - 1]) / 2.302585092994);

    const int MAX_M = 150;
    const int BCAPS[4] = {75, 81, 83, 89};
    static arb_t dp[4][151][151];
    for (int bi = 0; bi < 4; bi++) {
        arb_t b_a; arb_init(b_a); arb_set_si(b_a, BCAPS[bi]);
        arb_t vals[151];
        for (int c = 0; c <= MAX_M; c++) {
            arb_init(vals[c]);
            K_chain_ub_arb(vals[c], b_a, c);
        }
        for (int s = 0; s <= MAX_M; s++)
            for (int m = 0; m <= MAX_M; m++)
                arb_init(dp[bi][s][m]);
        for (int m = 1; m <= MAX_M; m++) arb_set(dp[bi][1][m], vals[m]);
        for (int s = 2; s <= MAX_M; s++) {
            for (int m = s; m <= MAX_M; m++) {
                arb_zero(dp[bi][s][m]);
                arb_t v; arb_init(v);
                for (int c = 1; c <= m - s + 1; c++) {
                    arb_add(v, dp[bi][s - 1][m - c], vals[c], PREC);
                    arf_t u1, u2; arf_init(u1); arf_init(u2);
                    arb_get_ubound_arf(u1, dp[bi][s][m], 256);
                    arb_get_ubound_arf(u2, v, 256);
                    if (arf_cmp(u2, u1) > 0) arb_set(dp[bi][s][m], v);
                    arf_clear(u1); arf_clear(u2);
                }
                arb_clear(v);
            }
        }
        for (int c = 0; c <= MAX_M; c++) arb_clear(vals[c]);
        arb_clear(b_a);
    }

    printf("\n=== 1024-BIT FLINT/ARB m-CYCLE EXCLUSION AUDIT (ALL m = 1..135, K < q_219 ~ 10^109.7) ===\n");
    int record_m = 0;
    int pure_record_m = 0;
    arb_t tmp; arb_init(tmp);
    for (int m = 1; m <= 135; m++) {
        arb_t thresh, lam, u0_ub, best_K, pure_K, qn_a, ratio, worst_ratio;
        arb_init(thresh); arb_init(lam); arb_init(u0_ub); arb_init(best_K); arb_init(pure_K);
        arb_init(qn_a); arb_init(ratio); arb_init(worst_ratio);
        arb_zero(worst_ratio);
        arb_mul_ui(thresh, EPS_STEP, (ulong)m, PREC);
        int worst_n = -1, second_n = -1, survivors = 0, pure_survivors = 0;
        double second_r = 0.0;

        for (int n = 0; n < NCONV - 1; n++) {
            if (arb_ge(ABS_DIFF[n], thresh)) continue;

            arb_mul(lam, ABS_DIFF[n], LN2, PREC);
            arb_set_ui(tmp, (ulong)m);
            arb_div(tmp, tmp, lam, PREC);
            arb_add_ui(tmp, tmp, 1, PREC);
            arb_log(tmp, tmp, PREC);
            arb_div(u0_ub, tmp, LN2, PREC);
            K_chain_ub_arb(best_K, u0_ub, m);
            arb_set(pure_K, best_K);

            for (int bi = 0; bi < 4; bi++) {
                arb_t inv_B, num, den, q_s;
                arb_init(inv_B); arb_init(num); arb_init(den); arb_init(q_s);
                arb_one(inv_B); arb_mul_2exp_si(inv_B, inv_B, -BCAPS[bi]);
                arb_mul_ui(num, inv_B, (ulong)m, PREC);
                arb_sub(num, lam, num, PREC);
                arb_sub(den, INV_X0, inv_B, PREC);
                if (arb_is_positive(num)) {
                    arb_div(q_s, num, den, PREC);
                    arf_t lb_s; arf_init(lb_s);
                    arb_get_lbound_arf(lb_s, q_s, 128);
                    long s = arf_get_si(lb_s, ARF_RND_FLOOR) + 1;
                    arf_clear(lb_s);
                    if (s >= 1 && s <= m) {
                        if (arb_lt(dp[bi][s][m], best_K)) arb_set(best_K, dp[bi][s][m]);
                    }
                }
                arb_clear(inv_B); arb_clear(num); arb_clear(den); arb_clear(q_s);
            }

            arb_set_fmpz(qn_a, Q[n]);
            arb_div(ratio, best_K, qn_a, PREC);
            arf_t r_ub, w_ub; arf_init(r_ub); arf_init(w_ub);
            arb_get_ubound_arf(r_ub, ratio, 128);
            arb_get_ubound_arf(w_ub, worst_ratio, 128);
            double rd = arf_get_d(r_ub, ARF_RND_CEIL);
            if (arf_cmp(r_ub, w_ub) > 0) {
                second_r = arf_get_d(w_ub, ARF_RND_CEIL); second_n = worst_n;
                arb_set(worst_ratio, ratio); worst_n = n;
            } else if (rd > second_r) {
                second_r = rd; second_n = n;
            }
            arf_clear(r_ub); arf_clear(w_ub);

            if (!arb_lt(best_K, qn_a)) survivors++;
            if (!arb_lt(pure_K, qn_a)) pure_survivors++;
        }
        arf_t w_ub; arf_init(w_ub); arb_get_ubound_arf(w_ub, worst_ratio, 64);
        double wr = arf_get_d(w_ub, ARF_RND_CEIL);
        arf_clear(w_ub);
        if (survivors == 0 && record_m == m - 1) record_m = m;
        if (pure_survivors == 0 && pure_record_m == m - 1) pure_record_m = m;
        if (m == 1 || m == 68 || m == 91 || m == 100 || m == 110 || m >= 121)
            printf("  m=%3d: worst=%.6f (n=%2d), 2nd=%.6f (n=%2d) ==> %s\n",
                   m, wr, worst_n, second_r, second_n,
                   (survivors == 0) ? "ARB-CERTIFIED IMPOSSIBLE" : "SURVIVES");
        arb_clear(thresh); arb_clear(lam); arb_clear(u0_ub); arb_clear(best_K); arb_clear(pure_K);
        arb_clear(qn_a); arb_clear(ratio); arb_clear(worst_ratio);
    }
    printf("\n==> CERTIFIED BOUND (WITH PIGEONHOLE DP): NO NONTRIVIAL m-CYCLES FOR m <= %d (m >= %d)\n",
           record_m, record_m + 1);
    printf("==> CERTIFIED BOUND (SINGLE-MINIMUM):     NO NONTRIVIAL m-CYCLES FOR m <= %d (m >= %d)\n",
           pure_record_m, pure_record_m + 1);

    /* 3. Laurent (2008) Corollary 2 asymptotic tail at K >= q_219 (strict log A_1 = 1, log A_2 = ln 3) */
    {
        arb_t q_last, b_p, u0_tail, K_tail, tail_ratio;
        arb_init(q_last); arb_init(b_p); arb_init(u0_tail); arb_init(K_tail); arb_init(tail_ratio);
        arb_set_fmpz(q_last, Q[NCONV - 1]);
        arb_mul_ui(b_p, q_last, 3, PREC);
        arb_log(b_p, b_p, PREC);
        arb_set_ui(tmp, 46); arb_div_ui(tmp, tmp, 100, PREC);
        arb_add(b_p, b_p, tmp, PREC);
        arb_sqr(b_p, b_p, PREC);
        arb_mul_ui(b_p, b_p, 252, PREC); arb_div_ui(b_p, b_p, 10, PREC);
        arb_mul(b_p, b_p, LN3, PREC);
        arb_div(u0_tail, b_p, LN2, PREC);
        arb_add_ui(u0_tail, u0_tail, 10, PREC);
        classical_tail_arb(K_tail, u0_tail, record_m);
        arb_div(tail_ratio, K_tail, q_last, PREC);
        printf("3. Laurent (2008) Cor. 2 tail at K >= q_%d (m=%d, log A_1=1): K_ub/q_%d = ",
               NCONV - 1, record_m, NCONV - 1);
        arb_printn(tail_ratio, 6, 0);
        printf(" << 1 (RIGOROUSLY < 1: %s)\n", arb_lt(K_tail, q_last) ? "YES" : "NO");
        if (!arb_lt(K_tail, q_last)) return 2;
        arb_clear(q_last); arb_clear(b_p); arb_clear(u0_tail); arb_clear(K_tail); arb_clear(tail_ratio);
    }

    /* 4. Exact Eliahou-Barina (X0 = 2^71) minimum cycle length audit in 1024-bit Arb */
    printf("\n=== ELIAHOU-BARINA (X0 = 2^71) MINIMUM CYCLE LENGTH AUDIT (1024-BIT ARB) ===\n");
    {
        arb_t ub, three_plus, rs, diff_r, pa, qa;
        arb_init(ub); arb_init(three_plus); arb_init(rs); arb_init(diff_r);
        arb_init(pa); arb_init(qa);
        arb_add_ui(three_plus, INV_X0, 3, PREC);
        arb_log(ub, three_plus, PREC);
        arb_div(ub, ub, LN2, PREC);

        fmpz_t ps, qs, tot;
        fmpz_init(ps); fmpz_init(qs); fmpz_init(tot);

        const char *labels[4] = {
            "conv n=21 (p_21/q_21)",
            "semi (p_21+p_22)/(q_21+q_22)",
            "conv n=23 (p_23/q_23)",
            "semi (p_23+p_22)/(q_23+q_22)"
        };
        for (int c = 0; c < 4; c++) {
            if (c == 0) { fmpz_set(ps, P[21]); fmpz_set(qs, Q[21]); }
            else if (c == 1) { fmpz_add(ps, P[21], P[22]); fmpz_add(qs, Q[21], Q[22]); }
            else if (c == 2) { fmpz_set(ps, P[23]); fmpz_set(qs, Q[23]); }
            else { fmpz_add(ps, P[23], P[22]); fmpz_add(qs, Q[23], Q[22]); }
            fmpz_add(tot, ps, qs);
            arb_set_fmpz(pa, ps); arb_set_fmpz(qa, qs); arb_div(rs, pa, qa, PREC);
            arb_sub(diff_r, rs, DELTA, PREC);
            printf("  %-30s: K=", labels[c]); fmpz_print(qs);
            printf(", K+L="); fmpz_print(ps);
            printf(", 2K+L="); fmpz_print(tot);
            printf("  |  in (log2 3, log2(3+2^-71))? %s\n",
                   (arb_gt(rs, DELTA) && arb_lt(rs, ub)) ? "YES" : "NO (RULED OUT)");
        }
        fmpz_clear(ps); fmpz_clear(qs); fmpz_clear(tot);
        arb_clear(ub); arb_clear(three_plus); arb_clear(rs); arb_clear(diff_r);
        arb_clear(pa); arb_clear(qa);
    }

    arb_clear(tmp);
    return (record_m == 130 && pure_record_m == 121) ? 0 : 3;
}
