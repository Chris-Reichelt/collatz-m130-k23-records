import Init

/-! A finite path crossing each intermediate integer height supplies a
strictly spanning survivor interval. No dynamical assumption is imposed. -/

namespace ExcursionCore

private theorem last_at_or_below (z : Nat → Nat) (L N : Nat) (hstart : z 0 ≤ L) :
    ∃ t, t ≤ N ∧ z t ≤ L ∧ ∀ i, t < i → i ≤ N → L < z i := by
  induction N with
  | zero => exact ⟨0, by omega, hstart, by omega⟩
  | succ N ih =>
    by_cases h : z (N+1) ≤ L
    · exact ⟨N+1, by omega, h, by omega⟩
    · obtain ⟨t, ht, hzt, hlast⟩ := ih
      refine ⟨t, by omega, hzt, ?_⟩
      intro i hi hN
      by_cases hle : i ≤ N
      · exact hlast i hi hle
      · have he : i = N+1 := by omega
        rw [he]
        omega

/-- P is the minimum number of steps from any state at most X to the
chosen peak at time N. From time N through time N+Q-1 states stay at
least X. The resulting witness survives steps 1,...,b-1 and spans L
strictly throughout its first D iterates. Both endpoint statements hold
when the horizon ends exactly at the peak. -/
theorem finite_crossing (z : Nat → Nat) (X L N P Q b D : Nat)
    (hstart : z 0 ≤ L) (hL : L ≤ X)
    (hascent : ∀ t, t ≤ N → z t ≤ X → t + P ≤ N)
    (hdescent : ∀ i, i < Q → X ≤ z (N + i))
    (hD : D ≤ P) (hb : b ≤ P + Q) :
    ∃ t, t ≤ N ∧ z t ≤ L ∧
      (∀ j, 0 < j → j ≤ D → L < z (t+j)) ∧
      (∀ j, j < b → z t ≤ z (t+j)) := by
  obtain ⟨t, ht, hzt, hlast⟩ := last_at_or_below z L N hstart
  have hP := hascent t ht (Nat.le_trans hzt hL)
  refine ⟨t, ht, hzt, ?_, ?_⟩
  · intro j hj hDj
    exact hlast (t+j) (by omega) (by omega)
  · intro j hj
    by_cases hz : j = 0
    · simp [hz]
    · by_cases hi : t+j ≤ N
      · have h := hlast (t+j) (by omega) hi
        omega
      · have h := hdescent (t+j-N) (by omega)
        have he : N + (t+j-N) = t+j := by omega
        rw [he] at h
        omega

#print axioms finite_crossing

end ExcursionCore
