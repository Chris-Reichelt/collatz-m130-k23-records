# No Nontrivial Collatz $m$-Cycles for $m \le 130$ and a Certified Density Bound $\pi_a(x) \gg x^{0.9295}$

**Author:** Brian Daley (Egra, `brian@egra.ai`)  
**Date:** December 2026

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

## Verified extensions

Two additional prefix rows extend the computer-assisted cycle exclusion through **132 local minima**. A 3-adic bound on the last odd run closes the remaining interval at **133**. The new scanner independently reproduced both zero-hit rows. [Scanner source](src/terras_sampled_r2.c) · [Assumptions, results and build commands](paper/verified_extensions.txt) · [Pinned reproduction package](https://github.com/Chris-Reichelt/collatz-verified-extensions/tree/601651da7173e9c2d3e440c0f60c8f90e70a53b5)

A separate Lean theorem proves that at least one seventh of the positive integers coprime to 3 that reach a given target and lie at or below $X$ are in $(X/2,X]$. It covers every natural target and cutoff. The cycle exclusion uses C searches and an integer audit. [Lean proof](lean/UnitAncestorShell.lean)

To reproduce the stored certificate using the checked companion revision, run the following commands, then follow its README.

```bash
git clone https://github.com/Chris-Reichelt/collatz-verified-extensions.git
git -C collatz-verified-extensions checkout --detach 601651da7173e9c2d3e440c0f60c8f90e70a53b5
```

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
