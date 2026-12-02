import ShellFive

/-! A five-row dual certificate at every power of three for the
uniform one-step additive potential used in `ShellFive.additive_bound`. -/

namespace ShellFive

/-- A positive integer representing 1/13 modulo 3^(k+1), with fixed phase modulo 9. -/
private theorem lift_witness (k : Nat) :
    ∃ u b : Nat, u % 9 = 7 ∧ 13*u = 1 + 3*(3^k*b) := by
  induction k with
  | zero => exact ⟨7, 30, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨u,b,hu,h⟩ := ih
    refine ⟨27*u-2, 9*b, by omega, ?_⟩
    have he : 3^(k+1)*(9*b) = 27*(3^k*b) := by
      rw [Nat.pow_succ, show 27 = 3*9 by decide]
      ac_rfl
    rw [he]
    omega

/-- Every periodic natural-valued potential of positive unit drift requires
a boundary budget at least five times its drift, at every modulus 3^k. -/
theorem five_row_obstruction (k d B : Nat) (W : Nat → Nat)
    (hmod : ∀ n, W n = W (n % 3^k))
    (hrows : ∀ n, UnitAncestorShell.Unit n → W n + d ≤ sumOver W (children n))
    (hbound : ∀ n, W n ≤ B) : 5*d ≤ B := by
  obtain ⟨u,b,hu,h⟩ := lift_witness k
  have hodd : oddChild (8*u) = u + 3^k*b := by unfold oddChild; omega
  have hw : W (oddChild (8*u)) = W u := by
    rw [hodd, hmod (u+3^k*b), Nat.add_mul_mod_self_left, ← hmod u]
  have h₁ := hrows u (by unfold UnitAncestorShell.Unit; omega)
  have h₂ := hrows (2*u) (by unfold UnitAncestorShell.Unit; omega)
  have h₄ := hrows (4*u) (by unfold UnitAncestorShell.Unit; omega)
  have h₈ := hrows (8*u) (by unfold UnitAncestorShell.Unit; omega)
  have h₁₆ := hrows (16*u) (by unfold UnitAncestorShell.Unit; omega)
  have a₁ : ¬Active u := by unfold Active; omega
  have a₂ : ¬Active (2*u) := by unfold Active; omega
  have a₄ : ¬Active (4*u) := by unfold Active; omega
  have a₈ : Active (8*u) := by unfold Active; omega
  have a₁₆ : ¬Active (16*u) := by unfold Active; omega
  simp [children, sumOver, a₁, a₂, a₄, a₈, a₁₆, hw, ← Nat.mul_assoc] at h₁ h₂ h₄ h₈ h₁₆
  have hmax := hbound (32*u)
  omega

#print axioms five_row_obstruction

end ShellFive
