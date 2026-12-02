import ShellFive

/-! A finite inverse-closed set forcing shell constant at least four. -/

namespace ShellFive.CutoffExample

def vertices : List Nat :=
  [58, 77, 116, 154, 205, 232, 308, 410, 464, 616, 820, 928]

def P (n : Nat) : Prop := n ∈ vertices

theorem closed_at_1000 : ClosedBelow P 1000 := by
  intro n y _ _ hp hy hu hT
  unfold UnitAncestorShell.Unit at hu
  simp [P, vertices] at hp ⊢
  unfold UnitAncestorShell.T at hT
  split at hT <;> omega

private theorem all_vertices (n : Nat) (hn : n ∈ vertices) :
    n ≤ 1000 ∧ UnitAncestorShell.Unit n := by
  simp [vertices] at hn
  unfold UnitAncestorShell.Unit
  omega

private theorem selected_vertices (D : ∀ n, Decidable (UnitAncestorShell.Unit n ∧ P n)) :
    (List.range 1001).filter (fun n =>
      @decide (UnitAncestorShell.Unit n ∧ P n) (D n)) |>.Perm vertices := by
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ List.nodup_range) (by decide)).mpr
  intro n
  simp only [List.mem_filter, List.mem_range]
  constructor
  · exact fun h => (of_decide_eq_true h.2).2
  · intro hn
    have ⟨hle, hu⟩ := all_vertices n hn
    exact ⟨by omega, decide_eq_true ⟨hu, hn⟩⟩

set_option maxRecDepth 3000 in
theorem totals : count P 1000 = 12 ∧ shell P 1000 = 3 := by
  constructor
  · change ((List.range 1001).filter _).length = 12
    exact (selected_vertices _).length_eq
  · change (((List.range 1001).filter _).filter _).length = 3
    exact ((selected_vertices _).filter (fun n => decide (1000 < 2*n))).length_eq

/-- Every universal integer ratio numerator/denominator for locally
inverse-closed sets must be at least four. -/
theorem constant_lower (num den : Nat)
    (h : ∀ (Q : Nat → Prop) (X : Nat), ClosedBelow Q X →
      den * count Q X ≤ num * shell Q X) : 4 * den ≤ num := by
  have he := h P 1000 closed_at_1000
  rw [totals.1, totals.2] at he
  omega

#print axioms closed_at_1000
#print axioms totals
#print axioms constant_lower

end ShellFive.CutoffExample
