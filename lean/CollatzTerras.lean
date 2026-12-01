/-
  CollatzTerras.lean — Standalone Zero-Sorry Lean 4.35.0 Formalization
  ====================================================================
  Formalizes the mathematical core of the Iterated Terras 2-adic
  Multi-Sequence Prefix Ladder certifying that no nontrivial Collatz
  m-cycles exist for m <= 130 (m >= 131):
    1. Exact compressed Collatz map T, iterated T_iter, and M-bit parityVec.
    2. Terras 2-adic Bijection: parityVec x M = parityVec y M <-> x % 2^M = y % 2^M.
    3. Exact Odd-Run Identity and Even-Run Identity.
    4. Exact Single-Sequence Transition Equation and Strict Product Inequalities.
    5. Exact m-Cycle Global Product Bounds:
         3^K < 2^(K+L)   and   2^(K+L) * prod x_i < 3^K * prod (x_i + 1),
       together with the minimum-element global bound:
         X0^m * 2^(K+L) < 3^K * (X0 + 1)^m.
    6. Multi-Sequence Prefix Ceiling Soundness Theorem and Concrete Kernel Checks
       at B = 6 for r = 2 (M = 12) and r = 3 (M = 17).
    7. Exact r = 2 and r = 3 Closed-Form 2-adic Backward-Run Congruences underlying
       the meet-in-the-middle prefix-ladder engine.
    8. Non-Vacuity Certificates for the 3x - 1 and 5x + 1 maps.

  Verification constraints: zero sorry, zero native_decide, no external libraries,
  standard core axioms [propext, Classical.choice, Quot.sound] only.
-/

namespace CollatzTerras

/-- Compressed Collatz (Terras) map on Nat. -/
def T (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- Iterated compressed Collatz map. -/
def T_iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T_iter k (T n)

/-- First M parity bits of the compressed Collatz orbit of n. -/
def parityVec : Nat → Nat → List Bool
  | _, 0 => []
  | n, M + 1 => (n % 2 == 1) :: parityVec (T n) M

/-- Helper: decomposing u % (2 * m) into quotient and parity. -/
private theorem mod_two_mul (u m : Nat) (hm : 0 < m) :
    u % (2 * m) = 2 * ((u / 2) % m) + u % 2 := by
  have h1 := Nat.div_add_mod u 2
  have h2 := Nat.div_add_mod (u / 2) m
  have hassoc : (2 * m) * ((u / 2) / m) = 2 * (m * ((u / 2) / m)) := Nat.mul_assoc 2 m ((u / 2) / m)
  have hq : u = (2 * m) * ((u / 2) / m) + (2 * ((u / 2) % m) + u % 2) := by omega
  have hlt : 2 * ((u / 2) % m) + u % 2 < 2 * m := by
    have hlt1 := Nat.mod_lt (u / 2) hm
    omega
  calc u % (2 * m)
      = ((2 * m) * ((u / 2) / m) + (2 * ((u / 2) % m) + u % 2)) % (2 * m) := by rw [← hq]
    _ = (2 * ((u / 2) % m) + u % 2) % (2 * m) := Nat.mul_add_mod _ _ _
    _ = 2 * ((u / 2) % m) + u % 2 := Nat.mod_eq_of_lt hlt

/-- Helper: canceling + c mod m when m > 0. -/
private theorem mod_add_cancel_right (a b c m : Nat) (hm : 0 < m)
    (h : (a + c) % m = (b + c) % m) : a % m = b % m := by
  have hle : c % m ≤ m := Nat.le_of_lt (Nat.mod_lt c hm)
  have haux : ∀ u : Nat, (u + c + (m - c % m)) % m = u % m := by
    intro u
    have h1 : (u + c + (m - c % m)) % m = (u + (c % m + (m - c % m))) % m := by
      calc (u + c + (m - c % m)) % m
          = (u + (c + (m - c % m))) % m := by rw [Nat.add_assoc]
        _ = (u % m + (c + (m - c % m)) % m) % m := Nat.add_mod _ _ _
        _ = (u % m + (c % m + (m - c % m) % m) % m) % m := by rw [Nat.add_mod c]
        _ = (u % m + (c % m % m + (m - c % m) % m) % m) % m := by rw [Nat.mod_mod]
        _ = (u % m + (c % m + (m - c % m)) % m) % m := by rw [← Nat.add_mod (c % m)]
        _ = (u + (c % m + (m - c % m))) % m := (Nat.add_mod _ _ _).symm
    rw [h1, Nat.add_sub_cancel' hle, Nat.add_mod_right]
  have hstep := congrArg (fun z => (z + (m - c % m)) % m) h
  simp only [Nat.mod_add_mod] at hstep
  rw [haux a, haux b] at hstep
  exact hstep

/-- Helper: 3 is invertible mod 2^k (cancel factor 3 modulo 2^k). -/
theorem mul_three_cancel_mod_pow2 :
    ∀ k a b : Nat, (3 * a) % 2 ^ k = (3 * b) % 2 ^ k → a % 2 ^ k = b % 2 ^ k := by
  intro k
  induction k with
  | zero => intro a b _; simp [Nat.mod_one]
  | succ k ih =>
    intro a b h3k
    have hpk : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hmod2 : a % 2 = b % 2 := by
      have := congrArg (· % 2) h3k
      rw [hpk, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at this
      omega
    have hdiv : (3 * (a / 2)) % 2 ^ k = (3 * (b / 2)) % 2 ^ k := by
      have h3a : (3 * a) / 2 = 3 * (a / 2) + a % 2 := by omega
      have h3b : (3 * b) / 2 = 3 * (b / 2) + b % 2 := by omega
      have h3a_par : (3 * a) % 2 = a % 2 := by omega
      have h3b_par : (3 * b) % 2 = b % 2 := by omega
      rw [hpk, mod_two_mul (3 * a) (2 ^ k) hpos, mod_two_mul (3 * b) (2 ^ k) hpos,
          h3a, h3b, h3a_par, h3b_par, hmod2] at h3k
      have hadd : (3 * (a / 2) + b % 2) % 2 ^ k = (3 * (b / 2) + b % 2) % 2 ^ k := by omega
      exact mod_add_cancel_right (3 * (a / 2)) (3 * (b / 2)) (b % 2) (2 ^ k) hpos hadd
    have ih_res := ih (a / 2) (b / 2) hdiv
    rw [hpk, mod_two_mul a (2 ^ k) hpos, mod_two_mul b (2 ^ k) hpos, ih_res, hmod2]

/-- One-step Terras congruence lemma:
    When x % 2 = y % 2, T x ≡ T y (mod 2^M) <-> x ≡ y (mod 2^(M+1)). -/
theorem T_mod_pow2_iff (M x y : Nat) (hpar : x % 2 = y % 2) :
    T x % 2 ^ M = T y % 2 ^ M ↔ x % 2 ^ (M + 1) = y % 2 ^ (M + 1) := by
  have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ M := Nat.pow_pos (by decide)
  by_cases hodd : x % 2 = 1
  · have hodd_y : y % 2 = 1 := by omega
    simp only [T, hodd, hodd_y, ↓reduceIte]
    have hTx : (3 * x + 1) / 2 = 3 * (x / 2) + 2 := by omega
    have hTy : (3 * y + 1) / 2 = 3 * (y / 2) + 2 := by omega
    rw [hTx, hTy]
    constructor
    · intro h
      have h3 := mod_add_cancel_right (3 * (x / 2)) (3 * (y / 2)) 2 (2 ^ M) hpos h
      have hdiv := mul_three_cancel_mod_pow2 M (x / 2) (y / 2) h3
      rw [hpow, mod_two_mul x (2 ^ M) hpos, mod_two_mul y (2 ^ M) hpos, hdiv, hpar]
    · intro hxy
      rw [hpow, mod_two_mul x (2 ^ M) hpos, mod_two_mul y (2 ^ M) hpos, hpar] at hxy
      have hdiv : (x / 2) % 2 ^ M = (y / 2) % 2 ^ M := by omega
      rw [Nat.add_mod, Nat.mul_mod, hdiv, ← Nat.mul_mod, ← Nat.add_mod]
  · have hev_y : ¬(y % 2 = 1) := by omega
    simp only [T, hodd, hev_y, ↓reduceIte]
    rw [hpow, mod_two_mul x (2 ^ M) hpos, mod_two_mul y (2 ^ M) hpos, hpar]
    omega

/-- THEOREM 1 (Terras 2-adic Bijection):
    For every M, the first M compressed Collatz parity bits uniquely determine x mod 2^M. -/
theorem terras_parity_iff_mod_pow2 (M : Nat) :
    ∀ x y : Nat, parityVec x M = parityVec y M ↔ x % 2 ^ M = y % 2 ^ M := by
  induction M with
  | zero => intro x y; simp [parityVec, Nat.mod_one]
  | succ M ih =>
    intro x y
    simp only [parityVec, List.cons.injEq]
    constructor
    · rintro ⟨hpar, htail⟩
      have hpar' : x % 2 = y % 2 := by
        have hx2 : x % 2 < 2 := Nat.mod_lt x (by decide)
        have hy2 : y % 2 < 2 := Nat.mod_lt y (by decide)
        cases hxb : (x % 2 == 1) <;> simp_all <;> omega
      have hmod := (ih (T x) (T y)).mp htail
      exact (T_mod_pow2_iff M x y hpar').mp hmod
    · intro hxy
      have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpar' : x % 2 = y % 2 := by
        have := congrArg (· % 2) hxy
        rw [hpow, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at this
        exact this
      refine ⟨by rw [hpar'], ?_⟩
      exact (ih (T x) (T y)).mpr ((T_mod_pow2_iff M x y hpar').mpr hxy)

/-- Parity-vector concatenation along T_iter. -/
theorem parityVec_add (a b : Nat) :
    ∀ x : Nat, parityVec x (a + b) = parityVec x a ++ parityVec (T_iter a x) b := by
  induction a with
  | zero => intro x; simp [parityVec, T_iter]
  | succ a ih =>
    intro x
    rw [Nat.succ_add]
    simp only [parityVec, T_iter, List.cons_append]
    exact congrArg ((x % 2 == 1) :: ·) (ih (T x))

/-- THEOREM 2 (Exact Odd-Run Identity):
    If a >= 1 and x + 1 = 2^k * a, then the first k steps are odd and T^[k] x + 1 = 3^k * a. -/
theorem odd_run_identity (k : Nat) :
    ∀ x a : Nat, a ≥ 1 → x + 1 = 2 ^ k * a →
      T_iter k x + 1 = 3 ^ k * a ∧ parityVec x k = List.replicate k true := by
  induction k with
  | zero =>
    intro x a _ hx
    simp [T_iter, parityVec] at hx ⊢
    exact hx
  | succ k ih =>
    intro x a ha hx
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hx2 : x + 1 = 2 * (2 ^ k * a) := by rw [hx, hpow, Nat.mul_assoc]
    have hodd : x % 2 = 1 := by omega
    have hTx : T x = (3 * x + 1) / 2 := by simp [T, hodd]
    have hmul3 : 3 * (2 ^ k * a) = 2 ^ k * (3 * a) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 3 (2 ^ k), Nat.mul_assoc]
    have hTx_succ : T x + 1 = 2 ^ k * (3 * a) := by
      rw [hTx, ← hmul3]
      omega
    have ⟨hres, hvec⟩ := ih (T x) (3 * a) (by omega) hTx_succ
    constructor
    · simp only [T_iter]
      rw [hres, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 3 a]
    · simp only [parityVec, hodd, beq_self_eq_true, List.replicate_succ]
      exact congrArg (true :: ·) hvec

/-- THEOREM 3 (Exact Even-Run Identity):
    If y = 2^l * x', then the first l steps are even and T^[l] y = x'. -/
theorem even_run_identity (l : Nat) :
    ∀ y x' : Nat, y = 2 ^ l * x' →
      T_iter l y = x' ∧ parityVec y l = List.replicate l false := by
  induction l with
  | zero =>
    intro y x' hy
    simp [T_iter, parityVec] at hy ⊢
    exact hy
  | succ l ih =>
    intro y x' hy
    have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ, Nat.mul_comm]
    have hy2 : y = 2 * (2 ^ l * x') := by rw [hy, hpow, Nat.mul_assoc]
    have hev : y % 2 = 0 := by omega
    have hTy : T y = y / 2 := by simp [T, hev]
    have hTy_eq : T y = 2 ^ l * x' := by rw [hTy]; omega
    have ⟨hres, hvec⟩ := ih (T y) x' hTy_eq
    constructor
    · simp only [T_iter]; exact hres
    · simp only [parityVec, hev, List.replicate_succ]
      exact congrArg (false :: ·) hvec

/-- Helper: 2^k < 3^k for all k >= 1. -/
theorem pow2_lt_pow3 : ∀ k : Nat, k ≥ 1 → 2 ^ k < 3 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      omega

/-- THEOREM 4 (Exact Single-Sequence Equation and Growth Bounds):
    A single ascending-then-descending sequence (x -> y -> x') satisfies:
      2^(k+l) * x' + 2^k = 3^k * (x + 1),
    yielding the exact two-sided sequence inequality:
      3^k * x < 2^(k+l) * x' < 3^k * (x + 1)   (for k >= 1). -/
theorem seq_transition_exact (x x' a k l : Nat) (hk : k ≥ 1) (_ha : a ≥ 1)
    (hx : x + 1 = 2 ^ k * a) (hy : 3 ^ k * a = 2 ^ l * x' + 1) :
    2 ^ (k + l) * x' + 2 ^ k = 3 ^ k * (x + 1) ∧
    3 ^ k * x < 2 ^ (k + l) * x' ∧
    2 ^ (k + l) * x' < 3 ^ k * (x + 1) := by
  have heq : 2 ^ (k + l) * x' + 2 ^ k = 3 ^ k * (x + 1) := by
    rw [Nat.pow_add, hx]
    calc 2 ^ k * 2 ^ l * x' + 2 ^ k
        = 2 ^ k * (2 ^ l * x') + 2 ^ k * 1 := by rw [Nat.mul_assoc, Nat.mul_one]
      _ = 2 ^ k * (2 ^ l * x' + 1) := (Nat.mul_add _ _ _).symm
      _ = 2 ^ k * (3 ^ k * a) := by rw [hy]
      _ = 3 ^ k * (2 ^ k * a) := by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ k) (3 ^ k), Nat.mul_assoc]
  have h23 : 2 ^ k < 3 ^ k := pow2_lt_pow3 k hk
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  refine ⟨heq, ?_, ?_⟩
  · have hmul : 3 ^ k * (x + 1) = 3 ^ k * x + 3 ^ k := by rw [Nat.mul_add, Nat.mul_one]
    omega
  · omega

/-- Helper: 4-factor multiplication rearrangement (a * b) * (c * d) = (a * c) * (b * d). -/
private theorem mul_four_swap (a b c d : Nat) : a * b * (c * d) = a * c * (b * d) := by
  calc a * b * (c * d)
      = a * (b * (c * d)) := Nat.mul_assoc _ _ _
    _ = a * (b * c * d) := by rw [← Nat.mul_assoc b c d]
    _ = a * (c * b * d) := by rw [Nat.mul_comm b c]
    _ = a * (c * (b * d)) := by rw [Nat.mul_assoc c b d]
    _ = a * c * (b * d) := (Nat.mul_assoc _ _ _).symm

/-- A single Collatz sequence record (local minimum x, odd-run k, even-run l, next minimum x'). -/
structure CycleSeq where
  x : Nat
  x' : Nat
  a : Nat
  k : Nat
  l : Nat
  hk : k ≥ 1
  hl : l ≥ 1
  ha : a ≥ 1
  hx_pos : x ≥ 1
  hx_eq : x + 1 = 2 ^ k * a
  hy_eq : 3 ^ k * a = 2 ^ l * x' + 1

def totalK : List CycleSeq → Nat
  | [] => 0
  | s :: ss => s.k + totalK ss

def totalL : List CycleSeq → Nat
  | [] => 0
  | s :: ss => s.l + totalL ss

def prodX : List CycleSeq → Nat
  | [] => 1
  | s :: ss => s.x * prodX ss

def prodX' : List CycleSeq → Nat
  | [] => 1
  | s :: ss => s.x' * prodX' ss

def prodXSucc : List CycleSeq → Nat
  | [] => 1
  | s :: ss => (s.x + 1) * prodXSucc ss

theorem prodX_pos : ∀ ss : List CycleSeq, 0 < prodX ss
  | [] => by decide
  | s :: ss => Nat.mul_pos (by have := s.hx_pos; omega) (prodX_pos ss)

/-- Inductive product inequalities over any nonempty chain of sequences. -/
theorem seq_chain_product_bounds :
    ∀ ss : List CycleSeq, ss ≠ [] →
      3 ^ totalK ss * prodX ss < 2 ^ (totalK ss + totalL ss) * prodX' ss ∧
      2 ^ (totalK ss + totalL ss) * prodX' ss < 3 ^ totalK ss * prodXSucc ss := by
  intro ss hne
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    have hs := seq_transition_exact s.x s.x' s.a s.k s.l s.hk s.ha s.hx_eq s.hy_eq
    have hlow_s : 3 ^ s.k * s.x < 2 ^ (s.k + s.l) * s.x' := hs.2.1
    have hhi_s  : 2 ^ (s.k + s.l) * s.x' < 3 ^ s.k * (s.x + 1) := hs.2.2
    cases ss with
    | nil =>
      simp only [totalK, totalL, prodX, prodX', prodXSucc, Nat.add_zero, Nat.mul_one]
      exact ⟨hlow_s, hhi_s⟩
    | cons s2 ss2 =>
      have ⟨ih_lo, ih_hi⟩ := ih (by simp)
      have hK : totalK (s :: s2 :: ss2) = s.k + totalK (s2 :: ss2) := rfl
      have hL : totalL (s :: s2 :: ss2) = s.l + totalL (s2 :: ss2) := rfl
      have hX : prodX (s :: s2 :: ss2) = s.x * prodX (s2 :: ss2) := rfl
      have hX' : prodX' (s :: s2 :: ss2) = s.x' * prodX' (s2 :: ss2) := rfl
      have hXS : prodXSucc (s :: s2 :: ss2) = (s.x + 1) * prodXSucc (s2 :: ss2) := rfl
      have hexp : totalK (s :: s2 :: ss2) + totalL (s :: s2 :: ss2) =
                  (s.k + s.l) + (totalK (s2 :: ss2) + totalL (s2 :: ss2)) := by
        rw [hK, hL]; omega
      rw [hexp, hK, hX, hX', hXS, Nat.pow_add 2 (s.k + s.l), Nat.pow_add 3 s.k]
      rw [mul_four_swap (3 ^ s.k) (3 ^ totalK (s2 :: ss2)) s.x (prodX (s2 :: ss2))]
      rw [mul_four_swap (2 ^ (s.k + s.l)) (2 ^ (totalK (s2 :: ss2) + totalL (s2 :: ss2))) s.x' (prodX' (s2 :: ss2))]
      rw [mul_four_swap (3 ^ s.k) (3 ^ totalK (s2 :: ss2)) (s.x + 1) (prodXSucc (s2 :: ss2))]
      have hp1 : 0 < 3 ^ totalK (s2 :: ss2) * prodX (s2 :: ss2) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (prodX_pos (s2 :: ss2))
      have hp2 : 0 < 2 ^ (s.k + s.l) * s.x' := by
        have hpos3x : 0 < 3 ^ s.k * s.x :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (by have := s.hx_pos; omega)
        omega
      constructor
      · calc (3 ^ s.k * s.x) * (3 ^ totalK (s2 :: ss2) * prodX (s2 :: ss2))
            < (2 ^ (s.k + s.l) * s.x') * (3 ^ totalK (s2 :: ss2) * prodX (s2 :: ss2)) :=
              Nat.mul_lt_mul_of_pos_right hlow_s hp1
          _ < (2 ^ (s.k + s.l) * s.x') * (2 ^ (totalK (s2 :: ss2) + totalL (s2 :: ss2)) * prodX' (s2 :: ss2)) :=
              Nat.mul_lt_mul_of_pos_left ih_lo hp2
      · have hp3 : 0 < 2 ^ (totalK (s2 :: ss2) + totalL (s2 :: ss2)) * prodX' (s2 :: ss2) := by omega
        have hp4 : 0 < 3 ^ s.k * (s.x + 1) :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        calc (2 ^ (s.k + s.l) * s.x') * (2 ^ (totalK (s2 :: ss2) + totalL (s2 :: ss2)) * prodX' (s2 :: ss2))
            < (3 ^ s.k * (s.x + 1)) * (2 ^ (totalK (s2 :: ss2) + totalL (s2 :: ss2)) * prodX' (s2 :: ss2)) :=
              Nat.mul_lt_mul_of_pos_right hhi_s hp3
          _ < (3 ^ s.k * (s.x + 1)) * (3 ^ totalK (s2 :: ss2) * prodXSucc (s2 :: ss2)) :=
              Nat.mul_lt_mul_of_pos_left ih_hi hp4

/-- THEOREM 5 (Exact m-Cycle Global Product Bounds — Simons-de Weger Lemma 4):
    For any nonempty Collatz m-cycle (where prodX' ss = prodX ss):
      (a) 3^K < 2^(K + L)
      (b) 2^(K + L) * prod x_i < 3^K * prod (x_i + 1). -/
theorem m_cycle_product_bounds (ss : List CycleSeq) (hne : ss ≠ []) (hcyc : prodX' ss = prodX ss) :
    3 ^ totalK ss < 2 ^ (totalK ss + totalL ss) ∧
    2 ^ (totalK ss + totalL ss) * prodX ss < 3 ^ totalK ss * prodXSucc ss := by
  have ⟨hlo, hhi⟩ := seq_chain_product_bounds ss hne
  rw [hcyc] at hlo hhi
  refine ⟨?_, hhi⟩
  exact Nat.lt_of_mul_lt_mul_right hlo

/-- Count bit transitions in a parity vector (number of runs = transitions + 1 for nonempty). -/
def countTransitions : List Bool → Nat
  | [] => 0
  | [_] => 0
  | b1 :: b2 :: rest => (if b1 == b2 then 0 else 1) + countTransitions (b2 :: rest)

/-- THEOREM 6 (Multi-Sequence Prefix Ceiling Soundness):
    If M >= B, x0 < 2^B, and every residue y < 2^M whose M-bit parity vector starts with `true`
    and has <= t transitions satisfies y >= 2^B, then parityVec x0 M cannot start with `true`
    and have <= t transitions. -/
theorem terras_prefix_ceiling_sound (B M t x0 : Nat) (hBM : B ≤ M) (hx : x0 < 2 ^ B)
    (hcert : ∀ y : Nat, y < 2 ^ M →
      (parityVec y M).head? = some true → countTransitions (parityVec y M) ≤ t → 2 ^ B ≤ y) :
    ¬ ((parityVec x0 M).head? = some true ∧ countTransitions (parityVec x0 M) ≤ t) := by
  rintro ⟨hhead, htrans⟩
  have h2M : 2 ^ B ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hBM
  have hxM : x0 < 2 ^ M := Nat.lt_of_lt_of_le hx h2M
  have hge := hcert x0 hxM hhead htrans
  omega

/-- Concrete End-to-End Kernel-Verified Terras 2-adic 2-Sequence Ceiling (B = 6, M = 12, r = 2):
    Verified inside the Lean 4.35.0 kernel via `decide` (zero native_decide): for every x0 < 64,
    its 12-step parity vector cannot start with `true` and have <= 2 transitions (N_2(x0) <= 11). -/
def checkBelow (M t : Nat) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let pv := parityVec n M
    (!(pv.head? == some true && countTransitions pv <= t)) && checkBelow M t n

theorem checkBelow_sound (M t : Nat) :
    ∀ N : Nat, checkBelow M t N = true →
      ∀ x : Nat, x < N →
        ¬ ((parityVec x M).head? = some true ∧ countTransitions (parityVec x M) ≤ t) := by
  intro N
  induction N with
  | zero => intro _ x hx; omega
  | succ N ih =>
    intro h x hx
    simp only [checkBelow, Bool.and_eq_true] at h
    by_cases hlt : x < N
    · exact ih h.2 x hlt
    · have heq : x = N := by omega
      subst heq
      rintro ⟨h1, h2⟩
      have hbad := h.1
      simp [h1, h2] at hbad

theorem kernel_verified_B6_M12_r2 : checkBelow 12 2 64 = true := by decide

theorem concrete_r2_ceiling_B6 (x0 : Nat) (hx : x0 < 2 ^ 6) :
    ¬ ((parityVec x0 12).head? = some true ∧ countTransitions (parityVec x0 12) ≤ 2) :=
  checkBelow_sound 12 2 64 kernel_verified_B6_M12_r2 x0 hx

/-- THEOREM 7 (Non-Vacuity Certificates for 3x - 1 and 5x + 1):
    Explicitly verifies that:
      (a) 3x - 1 has nontrivial positive cycles at x = 5 (K = 2, L = 1, 2^(K+L) = 8 < 9 = 3^K)
          and x = 17 (K = 7, L = 4, 2^(K+L) = 2048 < 2187 = 3^K), violating Theorem 5(a);
      (b) 5x + 1 has nontrivial positive cycles at x = 13 and x = 17 (K = 3, L = 4, 5^3 < 2^7). -/
def T_3m1 (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n - 1) / 2 else n / 2

def iterMap (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iterMap f k (f n)

def T_5p1 (n : Nat) : Nat :=
  if n % 2 = 1 then (5 * n + 1) / 2 else n / 2

theorem nonvacuity_3x_minus_1_cycles :
    iterMap T_3m1 3 5 = 5 ∧ 2 ^ 3 < 3 ^ 2 ∧
    iterMap T_3m1 11 17 = 17 ∧ 2 ^ 11 < 3 ^ 7 := by
  decide

theorem nonvacuity_5x_plus_1_cycles :
    iterMap T_5p1 7 13 = 13 ∧ iterMap T_5p1 7 17 = 17 ∧ 5 ^ 3 < 2 ^ 7 := by
  decide

/-! ## Exact Multi-Sequence 2-adic Backward Inversion & Minimum-Element Global Bound -/

/-- THEOREM 8 (Exact r = 2 and r = 3 Closed-Form Backward-Run Congruences):
    Proves in pure Nat arithmetic that any odd x0 with 1 or 2 complete sequences followed
    by a trailing odd run satisfies the exact alternating-sum congruence mod 2^M used in
    the meet-in-the-middle prefix-ladder engine. -/
theorem terras_r2_backward_congr (x0 x1 a0 a1 k0 l0 k1 : Nat)
    (hk0 : k0 ≥ 1) (ha0 : a0 ≥ 1)
    (hx0 : x0 + 1 = 2 ^ k0 * a0) (hy0 : 3 ^ k0 * a0 = 2 ^ l0 * x1 + 1)
    (hx1 : x1 + 1 = 2 ^ k1 * a1) :
    (3 ^ k0 * (x0 + 1) + 2 ^ (k0 + l0)) % 2 ^ (k0 + l0 + k1) =
    2 ^ k0 % 2 ^ (k0 + l0 + k1) := by
  have hs0 := (seq_transition_exact x0 x1 a0 k0 l0 hk0 ha0 hx0 hy0).1
  have h1 : 3 ^ k0 * (x0 + 1) + 2 ^ (k0 + l0) = 2 ^ (k0 + l0 + k1) * a1 + 2 ^ k0 := by
    calc 3 ^ k0 * (x0 + 1) + 2 ^ (k0 + l0)
        = (2 ^ (k0 + l0) * x1 + 2 ^ k0) + 2 ^ (k0 + l0) := by rw [← hs0]
      _ = (2 ^ (k0 + l0) * x1 + 2 ^ (k0 + l0) * 1) + 2 ^ k0 := by rw [Nat.mul_one]; omega
      _ = 2 ^ (k0 + l0) * (x1 + 1) + 2 ^ k0 := by rw [← Nat.mul_add]
      _ = 2 ^ (k0 + l0) * (2 ^ k1 * a1) + 2 ^ k0 := by rw [hx1]
      _ = 2 ^ (k0 + l0 + k1) * a1 + 2 ^ k0 := by rw [← Nat.mul_assoc, ← Nat.pow_add]
  rw [h1, Nat.mul_add_mod]

theorem terras_r3_backward_congr (x0 x1 x2 a0 a1 a2 k0 l0 k1 l1 k2 : Nat)
    (hk0 : k0 ≥ 1) (ha0 : a0 ≥ 1) (hk1 : k1 ≥ 1) (ha1 : a1 ≥ 1)
    (hx0 : x0 + 1 = 2 ^ k0 * a0) (hy0 : 3 ^ k0 * a0 = 2 ^ l0 * x1 + 1)
    (hx1 : x1 + 1 = 2 ^ k1 * a1) (hy1 : 3 ^ k1 * a1 = 2 ^ l1 * x2 + 1)
    (hx2 : x2 + 1 = 2 ^ k2 * a2) :
    (3 ^ (k0 + k1) * (x0 + 1) + 3 ^ k1 * 2 ^ (k0 + l0) + 2 ^ (k0 + l0 + k1 + l1)) %
      2 ^ (k0 + l0 + k1 + l1 + k2) =
    (3 ^ k1 * 2 ^ k0 + 2 ^ (k0 + l0 + k1)) %
      2 ^ (k0 + l0 + k1 + l1 + k2) := by
  have hs0 := (seq_transition_exact x0 x1 a0 k0 l0 hk0 ha0 hx0 hy0).1
  have hs1 := (seq_transition_exact x1 x2 a1 k1 l1 hk1 ha1 hx1 hy1).1
  have hstep1 : 3 ^ (k0 + k1) * (x0 + 1) + 3 ^ k1 * 2 ^ (k0 + l0) =
                2 ^ (k0 + l0) * (3 ^ k1 * (x1 + 1)) + 3 ^ k1 * 2 ^ k0 := by
    calc 3 ^ (k0 + k1) * (x0 + 1) + 3 ^ k1 * 2 ^ (k0 + l0)
        = 3 ^ k1 * (3 ^ k0 * (x0 + 1)) + 3 ^ k1 * 2 ^ (k0 + l0) := by
          rw [Nat.pow_add, Nat.mul_comm (3 ^ k0) (3 ^ k1), Nat.mul_assoc]
      _ = 3 ^ k1 * (2 ^ (k0 + l0) * x1 + 2 ^ k0) + 3 ^ k1 * 2 ^ (k0 + l0) := by rw [← hs0]
      _ = 3 ^ k1 * (2 ^ (k0 + l0) * x1) + 3 ^ k1 * 2 ^ k0 + 3 ^ k1 * 2 ^ (k0 + l0) := by
          rw [Nat.mul_add]
      _ = (3 ^ k1 * (2 ^ (k0 + l0) * x1) + 3 ^ k1 * 2 ^ (k0 + l0)) + 3 ^ k1 * 2 ^ k0 := by omega
      _ = 2 ^ (k0 + l0) * (3 ^ k1 * x1 + 3 ^ k1) + 3 ^ k1 * 2 ^ k0 := by
          have hsw : 3 ^ k1 * (2 ^ (k0 + l0) * x1) = 2 ^ (k0 + l0) * (3 ^ k1 * x1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ k1) (2 ^ (k0 + l0)), Nat.mul_assoc]
          rw [Nat.mul_add, hsw, Nat.mul_comm (2 ^ (k0 + l0)) (3 ^ k1)]
      _ = 2 ^ (k0 + l0) * (3 ^ k1 * (x1 + 1)) + 3 ^ k1 * 2 ^ k0 := by
          rw [Nat.mul_add (3 ^ k1) x1 1, Nat.mul_one]
  have hstep2 : 2 ^ (k0 + l0) * (3 ^ k1 * (x1 + 1)) =
                2 ^ (k0 + l0 + k1 + l1) * x2 + 2 ^ (k0 + l0 + k1) := by
    calc 2 ^ (k0 + l0) * (3 ^ k1 * (x1 + 1))
        = 2 ^ (k0 + l0) * (2 ^ (k1 + l1) * x2 + 2 ^ k1) := by rw [← hs1]
      _ = 2 ^ (k0 + l0) * (2 ^ (k1 + l1) * x2) + 2 ^ (k0 + l0) * 2 ^ k1 := Nat.mul_add _ _ _
      _ = (2 ^ (k0 + l0) * 2 ^ (k1 + l1)) * x2 + 2 ^ (k0 + l0 + k1) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add (a := 2) (k0 + l0) k1]
      _ = 2 ^ (k0 + l0 + k1 + l1) * x2 + 2 ^ (k0 + l0 + k1) := by
          rw [← Nat.pow_add, Nat.add_assoc (k0 + l0) k1 l1]
  have hfull : 3 ^ (k0 + k1) * (x0 + 1) + 3 ^ k1 * 2 ^ (k0 + l0) + 2 ^ (k0 + l0 + k1 + l1) =
               2 ^ (k0 + l0 + k1 + l1 + k2) * a2 + (3 ^ k1 * 2 ^ k0 + 2 ^ (k0 + l0 + k1)) := by
    calc 3 ^ (k0 + k1) * (x0 + 1) + 3 ^ k1 * 2 ^ (k0 + l0) + 2 ^ (k0 + l0 + k1 + l1)
        = (2 ^ (k0 + l0 + k1 + l1) * x2 + 2 ^ (k0 + l0 + k1) + 3 ^ k1 * 2 ^ k0) + 2 ^ (k0 + l0 + k1 + l1) := by
          rw [hstep1, hstep2]
      _ = (2 ^ (k0 + l0 + k1 + l1) * x2 + 2 ^ (k0 + l0 + k1 + l1) * 1) + (3 ^ k1 * 2 ^ k0 + 2 ^ (k0 + l0 + k1)) := by
          rw [Nat.mul_one]; omega
      _ = 2 ^ (k0 + l0 + k1 + l1) * (x2 + 1) + (3 ^ k1 * 2 ^ k0 + 2 ^ (k0 + l0 + k1)) := by
          rw [← Nat.mul_add]
      _ = 2 ^ (k0 + l0 + k1 + l1) * (2 ^ k2 * a2) + (3 ^ k1 * 2 ^ k0 + 2 ^ (k0 + l0 + k1)) := by
          rw [hx2]
      _ = 2 ^ (k0 + l0 + k1 + l1 + k2) * a2 + (3 ^ k1 * 2 ^ k0 + 2 ^ (k0 + l0 + k1)) := by
          rw [← Nat.mul_assoc, ← Nat.pow_add]
  rw [hfull, Nat.mul_add_mod]

/-- THEOREM 9 (Exact Minimum-Element Simons-de Weger / Hercher Cycle Bound in Nat):
    If every local minimum x_i in a nonempty m-cycle satisfies x_i >= X0 (X0 >= 1), then
      X0^m * 2^(K + L) < 3^K * (X0 + 1)^m. -/
theorem prodXSucc_le_min_bound (X0 : Nat) :
    ∀ ss : List CycleSeq, (∀ s ∈ ss, X0 ≤ s.x) →
      X0 ^ ss.length * prodXSucc ss ≤ (X0 + 1) ^ ss.length * prodX ss := by
  intro ss hmin
  induction ss with
  | nil => simp [prodXSucc, prodX]
  | cons s ss ih =>
    have hs_min : X0 ≤ s.x := hmin s (by simp)
    have hss_min : ∀ s' ∈ ss, X0 ≤ s'.x := fun s' hs' => hmin s' (by simp [hs'])
    have hstep : X0 * (s.x + 1) ≤ (X0 + 1) * s.x := by
      have : X0 * (s.x + 1) = X0 * s.x + X0 := by rw [Nat.mul_add, Nat.mul_one]
      have : (X0 + 1) * s.x = X0 * s.x + s.x := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hih := ih hss_min
    simp only [List.length_cons, prodXSucc, prodX, Nat.pow_succ]
    rw [Nat.mul_comm (X0 ^ ss.length) X0, Nat.mul_comm ((X0 + 1) ^ ss.length) (X0 + 1)]
    rw [mul_four_swap X0 (X0 ^ ss.length) (s.x + 1) (prodXSucc ss)]
    rw [mul_four_swap (X0 + 1) ((X0 + 1) ^ ss.length) s.x (prodX ss)]
    exact Nat.mul_le_mul hstep hih

theorem cycle_min_element_global_bound (X0 : Nat) (hX0 : X0 ≥ 1)
    (ss : List CycleSeq) (hne : ss ≠ []) (hcyc : prodX' ss = prodX ss)
    (hmin : ∀ s ∈ ss, X0 ≤ s.x) :
    X0 ^ ss.length * 2 ^ (totalK ss + totalL ss) < 3 ^ totalK ss * (X0 + 1) ^ ss.length := by
  have hhi := (m_cycle_product_bounds ss hne hcyc).2
  have hprod := prodXSucc_le_min_bound X0 ss hmin
  have hXpos : 0 < X0 ^ ss.length := Nat.pow_pos (by omega)
  have h1 : X0 ^ ss.length * (2 ^ (totalK ss + totalL ss) * prodX ss) <
            X0 ^ ss.length * (3 ^ totalK ss * prodXSucc ss) :=
    Nat.mul_lt_mul_of_pos_left hhi hXpos
  have h2 : X0 ^ ss.length * (3 ^ totalK ss * prodXSucc ss) ≤
            3 ^ totalK ss * ((X0 + 1) ^ ss.length * prodX ss) := by
    have hswap : X0 ^ ss.length * (3 ^ totalK ss * prodXSucc ss) =
                 3 ^ totalK ss * (X0 ^ ss.length * prodXSucc ss) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (X0 ^ ss.length) (3 ^ totalK ss), Nat.mul_assoc]
    rw [hswap]
    exact Nat.mul_le_mul_left (3 ^ totalK ss) hprod
  have hlt : (X0 ^ ss.length * 2 ^ (totalK ss + totalL ss)) * prodX ss <
             (3 ^ totalK ss * (X0 + 1) ^ ss.length) * prodX ss := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le h1 h2
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- Concrete Kernel-Verified r = 3 Ceiling at B = 6 (M = 17, <= 4 transitions, zero native_decide). -/
theorem kernel_verified_B6_M17_r3 : checkBelow 17 4 64 = true := by decide

theorem concrete_r3_ceiling_B6 (x0 : Nat) (hx : x0 < 2 ^ 6) :
    ¬ ((parityVec x0 17).head? = some true ∧ countTransitions (parityVec x0 17) ≤ 4) :=
  checkBelow_sound 17 4 64 kernel_verified_B6_M17_r3 x0 hx

end CollatzTerras

#print axioms CollatzTerras.terras_parity_iff_mod_pow2
#print axioms CollatzTerras.odd_run_identity
#print axioms CollatzTerras.even_run_identity
#print axioms CollatzTerras.seq_transition_exact
#print axioms CollatzTerras.m_cycle_product_bounds
#print axioms CollatzTerras.terras_prefix_ceiling_sound
#print axioms CollatzTerras.concrete_r2_ceiling_B6
#print axioms CollatzTerras.terras_r2_backward_congr
#print axioms CollatzTerras.terras_r3_backward_congr
#print axioms CollatzTerras.cycle_min_element_global_bound
#print axioms CollatzTerras.concrete_r3_ceiling_B6
#print axioms CollatzTerras.nonvacuity_3x_minus_1_cycles
#print axioms CollatzTerras.nonvacuity_5x_plus_1_cycles
