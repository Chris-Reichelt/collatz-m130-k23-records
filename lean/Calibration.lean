import ClimbShield

/-! Finite endpoint calibration: nesting and exact localization of a challenger.
These theorems make no assertion that the least surviving source tends to infinity.
-/
namespace Calibration
open UnitAncestorShell ClimbShield

theorem iter_concat (a b n : Nat) :
    iter (a+b) n = iter b (iter a n) := by
  induction a generalizing n with
  | zero => simp [iter]
  | succ a ih => simpa [Nat.succ_add, iter] using ih (T n)

theorem odds_concat (a b n : Nat) :
    odds (a+b) n = odds a n + odds b (iter a n) := by
  induction a generalizing n with
  | zero => simp [odds, iter]
  | succ a ih =>
    simpa [Nat.succ_add, odds, iter, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using congrArg (fun z => z + n%2) (ih (T n))

/-- The actual k-step route maximizes gain at its endpoint among all
positive unit routes of at most 2k steps. Fractions are cross-multiplied. -/
def Calibrated (k u : Nat) : Prop :=
  Unit u ∧ ∀ j v : Nat, Unit v → j ≤ 2*k → iter j v = iter k u →
    3^(odds j v) * 2^k ≤ 3^(odds k u) * 2^j

/-- A later successful endpoint test implies every earlier test. -/
theorem calibrated_mono {k i u : Nat} (h : Calibrated k u) (hi : i≤k) :
    Calibrated i u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨h.1, ?_⟩
  intro j v hv hj hp
  have hp' : iter (j+d) v = iter (i+d) u := by
    rw [iter_concat, hp, iter_concat]
  have bound := h.2 (j+d) v hv (by omega) hp'
  simp only [odds_concat, hp, Nat.pow_add] at bound
  have factored :
      (3^(odds d (iter i u))*2^d) * (3^(odds j v)*2^i) ≤
      (3^(odds d (iter i u))*2^d) * (3^(odds i u)*2^j) := by
    calc
      _ = (3^(odds j v)*3^(odds d (iter i u)))*(2^i*2^d) := by ac_rfl
      _ ≤ (3^(odds i u)*3^(odds d (iter i u)))*(2^j*2^d) := bound
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left factored
    (Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) (Nat.two_pow_pos _))

theorem unit_step {u : Nat} (hu : Unit u) : Unit (T u) := by
  unfold UnitAncestorShell.Unit at *
  unfold T
  split <;> omega

theorem unit_iter (k u : Nat) (hu : Unit u) : Unit (iter k u) := by
  induction k generalizing u with
  | zero => exact hu
  | succ k ih => exact ih (T u) (unit_step hu)

/-- Passing calibration forces every tested prefix gain to be at least one. -/
theorem prefix_gain_ge_one {k i u : Nat} (h : Calibrated k u) (hi : i≤k) :
    2^i ≤ 3^(odds i u) := by
  have small := calibrated_mono h hi
  have bound := small.2 0 (iter i u) (unit_iter i u h.1) (by omega) (by rfl)
  simpa [odds] using bound

/-- A nonempty tested prefix has gain strictly greater than one. -/
theorem prefix_gain_gt_one {k i u : Nat} (h : Calibrated k u)
    (hi : i≤k) (hp : 0<i) : 2^i < 3^(odds i u) := by
  have lower := prefix_gain_ge_one h hi
  have ne : 2^i ≠ 3^(odds i u) := by
    intro eq
    have residues := congrArg (fun z => z%2) eq
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    simp [Nat.pow_succ, Nat.pow_mod] at residues
  omega

/-- Any strictly better physical route comes from v < endpoint/actual_gain.
This is an exact natural-number inequality, with no bound on the route length. -/
theorem better_source_bound (k j u v : Nat) (hv : 0<v)
    (hp : iter j v = iter k u)
    (hb : 3^(odds k u)*2^j < 3^(odds j v)*2^k) :
    3^(odds k u)*v < 2^k*iter k u := by
  have lower := path_lower j v
  rw [hp] at lower
  have strict := Nat.mul_lt_mul_of_pos_right hb hv
  have weak := Nat.mul_le_mul_left (2^k) lower
  have factored : (2^j)*(3^(odds k u)*v) <
      (2^j)*(2^k*iter k u) := by
    calc
      _ = (3^(odds k u)*2^j)*v := by ac_rfl
      _ < (3^(odds j v)*2^k)*v := strict
      _ = 2^k*(3^(odds j v)*v) := by ac_rfl
      _ ≤ 2^k*(2^j*iter k u) := weak
      _ = _ := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_left factored

#print axioms calibrated_mono
#print axioms prefix_gain_gt_one
#print axioms better_source_bound
end Calibration
