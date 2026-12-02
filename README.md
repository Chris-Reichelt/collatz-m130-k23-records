# No Nontrivial Collatz $m$-Cycles for $m \le 130$ and a Certified Density Bound $\pi_a(x) \gg x^{0.9295}$

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Date:** December 2026

## Verified extensions

Under the stated computational and logarithmic-form inputs, a nontrivial positive shortcut Collatz cycle has **at least 138 local minima**. The 137-minimum audit leaves one convergent interval and three possible pairs of step totals. A formula for consecutive terminal sequences reduces the remaining geometries to seven exhaustive searches. All 3,394,956,229 directly tested candidates fail a necessary condition. A separate result places a lower bound on the reciprocal mass of the remaining minima for every cycle length of at least 13 under an explicit logarithmic gap and twelve height conditions. [137-minimum proof](paper/cycle137_proof.txt) · [All-length theorem and exact hypotheses](paper/cluster_lemma.txt) · [Integer auditor](src/audit137.py)

The Lean results include the one-fifth ancestor shell theorem and its finite-deadline extension. Two further modules prove a bound on where smaller starts can first encounter an initial odd climb, and the inequality $u^3\le v$ for a path from $u$ to $v$ whose multiplicative gain is at least $v^{2/3}$. [Shell theorem](lean/ShellFive.lean) · [Deadline theorem](lean/ClockShell.lean) · [Odd-climb theorem](lean/ClimbShield.lean) · [Gain bound](lean/GainLocalization.lean)

The companion also gives a uniform bound on the sum of reciprocals along a finite path with distinct states. This yields an elementary first-exit criterion. An unbounded positive orbit would give a nonzero first-exit count at every sufficiently large scale. Whether this count vanishes at arbitrarily large scales remains open. Run the in-tree Python auditors with the explicit companion and baseline paths in the instructions. [Assumptions and commands](paper/verified_extensions.txt) · [Pinned companion](https://github.com/Chris-Reichelt/collatz-verified-extensions/tree/5180c60369253657ed6a04d1c70e09b42087f9c6) · [First-exit criterion](https://github.com/Chris-Reichelt/collatz-verified-extensions/tree/5180c60369253657ed6a04d1c70e09b42087f9c6/global_root) · [Record-gain analysis](https://github.com/Chris-Reichelt/collatz-verified-extensions/tree/5180c60369253657ed6a04d1c70e09b42087f9c6/global_theory)

For a positive start coprime to 3, compare its gain after $k$ steps with every positive unit route of at most $2k$ steps to the same endpoint. Let $A(k)$ be the smallest start that passes. The companion proves that $A(k)$ is nondecreasing and tends to infinity exactly when every positive orbit is bounded. Exact computation gives $A(128)=45{,}127$ and $A(129)>99{,}999$. Its growth at arbitrarily large depths remains open. The new Lean module proves that passing at one depth implies passing at each earlier depth, proves strict prefix gain, and bounds the source of any route with greater gain. The companion also gives a summable upper bound for the exponentially weighted dyadic first-exit counts. [Lean module](lean/Calibration.lean) · [Proofs and finite checks](https://github.com/Chris-Reichelt/collatz-verified-extensions/blob/8fd55a59a980f487fbab16aad803dfd5ebc58a5c/SCALE_PROOF_CHECKPOINT.txt)

## Summary of Results

This repository contains the complete preprint, arbitrary-precision C/FLINT/GMP certification engines, and standalone Lean 4.35.0 formalizations establishing two unconditional advances on the Collatz ($3n+1$) problem:

1. **Exclusion of Nontrivial Collatz $m$-Cycles for $m \le 130$ ($m \ge 131$):**
   Assuming Barina's computational verification threshold $X_0 = 2^{71}$, we prove that **no nontrivial Collatz $m$-cycle exists for $m \le 130$**, improving Christian Hercher's bound $m \le 91$ by $+39$ sequences. Even without multi-minimum pigeonhole decomposition, our iterated Terras $2$-adic meet-in-the-middle prefix ladders ($71$ certified transitions across four ladders $B_0 \in \{75, 81, 83, 89\}$; the $B_0 = 81$ ladder spans $60$ sequences from $81$ to $1{,}133{,}058$ bits and saves $39.27$ effective sequences) already establish $m \le 121$ from a single minimum alone. All $219$ Lagrange convergent intervals $[q_n, q_{n+1})$ up to $q_{219} \approx 5.143 \times 10^{109}$ (bottleneck $n = 43$: $K_{\mathrm{ub}}/q_{43} \le 0.944847 < 1$ at $m = 130$) and the asymptotic tail $K \ge q_{219}$ via Laurent (2008) Corollary 2 ($K_{\mathrm{ub}}/q_{219} < 8.63 \times 10^{-78}$) are certified in $1024$-bit FLINT/Arb ball arithmetic.

2. **Certified Krasikov–Lagarias Density Bound $\pi_a(x) \ge c_a\, x^{0.9295}$ at Level $k = 23$:**
   For every integer $a \ge 1$ with $3 \nmid a$, we establish
   $$\pi_a(x) \;=\; \#\{1 \le n \le x : \exists\, j \ge 0,\; T^j(n) = a\} \;\ge\; c_a\, x^{1859/2000} \;=\; c_a\, x^{0.9295}$$
   ($\lambda = 2^{1859/2000} \approx 1.9046158 > 1.90$) for all $x \ge 16a$ (and $x \ge 4$ for $a = 1$ with $c_1 > 2.6 \times 10^{-9}$), improving Krasikov–Lagarias (2003, $\alpha = 0.84$, $k = 11$) by $+0.0895$ and prior level-$20$ benchmarks ($\alpha \approx 0.91456$) by $+0.01494$. Using an exact $3\times$ reduction onto $\{2, 8\} \pmod 9$ and $6$-unrolled modulo-$27$ transitions, we certify the full rational exponent ladder with $0$ failures in exact $128$-bit integer + $256$-bit FLINT/Arb arithmetic:

| Level $k$ | Active States $2\cdot 3^{k-2}$ | Full Units $2\cdot 3^{k-1}$ | Certified Rational $\alpha$ | $\lambda = 2^\alpha$ | Exact Failures | $\min$ Ratio | Peak RAM |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $21$ | $2{,}324{,}522{,}934$ | $6{,}973{,}568{,}802$ | $23/25 = 0.9200$ | $1.8921153$ | $0$ | $1.000041831$ | $17.3\,\mathrm{GiB}$ |
| $22$ | $6{,}973{,}568{,}802$ | $20{,}920{,}706{,}406$ | $37/40 = 0.9250$ | $1.8986842$ | $0$ | $1.000032992$ | $52.0\,\mathrm{GiB}$ |
| **$23$** | **$20{,}920{,}706{,}406$** | **$62{,}762{,}119{,}218$** | **$1859/2000 = 0.9295$** | **$1.9046158$** | **$0$** | **$1.000032066$** | **$155.9\,\mathrm{GiB}$** |

## Scope & Contemporary Context (December 2026)

- **Cycle Exclusion Follow-Up:** Following the release of this repository, Chris Reichelt independently reproduced the $m \le 130$ prefix-ladder exclusion and extended it to $m \le 133$ using a $3$-adic endpoint bound ([`Chris-Reichelt/collatz-verified-extensions`](https://github.com/Chris-Reichelt/collatz-verified-extensions)). Note also Christian Hercher's 2026 corrigendum to Theorem 21 of his $m \le 91$ paper.
- **Predecessor-Density Context:** Our bound $\pi_a(x) \ge c_a x^{0.9295}$ is a record specifically within the classical Krasikov–Lagarias level-$k$ difference-inequality linear-programming framework (extending Krasikov–Lagarias 2003 at $k = 11$, $\alpha = 0.84$, and prior level-$18$/$20$ bounds). On the broader predecessor-density problem outside the Krasikov–Lagarias LP method, late-2026 preprints (currently undergoing community review) by Lech Mazur (*Positive Lower Density of Collatz Predecessors*, Sept 2026) and Naoufal El Jaouhari ([doi:10.5281/zenodo.23377671](https://doi.org/10.5281/zenodo.23377671), [doi:10.5281/zenodo.24143728](https://doi.org/10.5281/zenodo.24143728), Oct–Nov 2026) investigate positive lower natural density ($\pi_a(x) \ge c_a x$).
- **Verification Scope:** The two standalone Lean 4.35.0 files ($39$ theorems) formally verify the algebraic, $2$-adic Terras, $3\times$-reduction, mod-$27$ transition, and small-level structural foundations. The large-scale finite certifications ($m \le 130$ across all $219$ convergents and $k = 23$ across $62.76 \times 10^9$ residue classes) are verified by the independent C / GMP / FLINT–Arb programs in `src/`.

## Repository Contents

- [`paper/paper.pdf`](paper/paper.pdf) — Full 16-page preprint (PDF)
- [`paper/paper.tex`](paper/paper.tex) — Self-contained LaTeX source
- [`lean/CollatzTerras.lean`](lean/CollatzTerras.lean) — Standalone Lean 4.35.0 formalization of Terras $2$-adic bijection, $m$-cycle product bounds, backward-run congruences, and non-vacuity checks ($23$ public theorems, zero external dependencies)
- [`lean/CollatzKrasikov.lean`](lean/CollatzKrasikov.lean) — Standalone Lean 4.35.0 formalization of the exact $3\times$ reduction, all $6$ unrolled mod-$27$ even and odd transitions, $k = 3$ kernel certificate, and $3x+1$ vs $5x+1$ separation ($16$ public theorems, zero external dependencies)
- [`src/audit_m130_arb.c`](src/audit_m130_arb.c) — Self-contained $1024$-bit FLINT/Arb auditor certifying $m \le 130$ across all $K \in [1, \infty)$ in under $1$ second
- [`src/terras_super_ladder.c`](src/terras_super_ladder.c) — Exact unpruned meet-in-the-middle ($r = 3, 4, 5$) and rolling-register ($r = 2$) Terras prefix-ladder engine (GMP + OpenMP)
- [`src/krasikov_jacobi_cert.c`](src/krasikov_jacobi_cert.c) — Zero-copy $3\times$-reduced Jacobi solver + in-place $128$-bit integer / $256$-bit FLINT/Arb certifier ($k = 4 \dots 23$)
- [`src/Makefile`](src/Makefile) — Build and quick verification targets
- [`LICENSE`](LICENSE) — MIT License

## Building and Verifying

### 1. Formal Verification in Lean 4.35.0

Requires standalone Lean 4.35.0 (no Mathlib or external packages):

```bash
lean -j 2 lean/CollatzTerras.lean
lean -j 2 lean/CollatzKrasikov.lean
```

Both files verify in under $2$ seconds each with zero errors, zero warnings, zero `sorry`s, zero `native_decide`, and standard core axioms `[propext, Classical.choice, Quot.sound]` only.

### 2. Arbitrary-Precision C / FLINT / GMP Verification

Requires `gcc`, FLINT ($\ge 3.0$, including Arb), GMP, and OpenMP:

```bash
cd src
make all
./audit_m130_arb           # Self-contained 1024-bit Arb audit of m <= 130 (< 1s)
./terras_super_ladder 0    # Brute-force & checkpoint ground-truth validation (< 1s)
./krasikov_jacobi_cert 15  # Fast end-to-end exact 128-bit + Arb test at k = 15 (< 1s)
```

To reproduce the full prefix ladders ($B_0 \in \{81, 83, 89\}$) and the level-$23$ Krasikov–Lagarias certification (requires $\ge 160\,\mathrm{GiB}$ RAM):

```bash
./terras_super_ladder 1 12
./krasikov_jacobi_cert 23 12
```
