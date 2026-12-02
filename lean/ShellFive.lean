import UnitAncestorShell

/-! An additive potential on the positive units modulo 27 bounds the cumulative
size of every inverse-closed set by five times its size in the upper dyadic half. -/

namespace ShellFive
open UnitAncestorShell

local notation "U" => UnitAncestorShell.Unit

def Active (n : Nat) : Prop := n % 9 = 2 ∨ n % 9 = 8
instance (n : Nat) : Decidable (Active n) := inferInstanceAs (Decidable (_ ∨ _))

def oddChild (n : Nat) : Nat := (2*n-1)/3

def children (n : Nat) : List Nat :=
  if Active n then [2*n, oddChild n] else [2*n]

private theorem child_data {n y : Nat} (hu : U n) (hy : y ∈ children n) :
    U y ∧ T y = n := by
  unfold UnitAncestorShell.Unit at hu ⊢
  by_cases h : Active n
  · simp [children, h] at hy
    rcases hy with rfl | rfl
    · simp [T]; omega
    · unfold Active at h
      have hp : oddChild n % 2 = 1 := by unfold oddChild; omega
      constructor
      · unfold oddChild; omega
      · simp only [T, hp, ite_true]
        unfold oddChild
        omega
  · simp [children, h] at hy
    subst y
    simp [T]; omega

private theorem children_nodup {n : Nat} (hn : 0 < n) : (children n).Nodup := by
  unfold children
  split <;> simp [oddChild] <;> omega

/-- Closure under one inverse shortcut step on the positive integers prime to 3. -/
def Closed (P : Nat → Prop) : Prop := ∀ {n y}, U n → P n → U y → T y = n → P y

def sumOver (W : Nat → Nat) (xs : List Nat) : Nat := (xs.map W).sum

private theorem sum_erase (W : Nat → Nat) (y : Nat) (xs : List Nat) (hy : y ∈ xs) :
    sumOver W (xs.erase y) + W y = sumOver W xs := by
  induction xs with
  | nil => simp at hy
  | cons n xs ih =>
    by_cases h : n = y
    · subst n; simp [sumOver, Nat.add_comm]
    · have hm : y ∈ xs := (List.mem_cons.mp hy).resolve_left (Ne.symm h)
      rw [List.erase_cons_tail (by simpa using h)]
      have he := ih hm
      simp only [sumOver, List.map_cons, List.sum_cons] at he ⊢
      omega

private theorem sum_subset (W : Nat → Nat) (xs ys : List Nat) (hd : xs.Nodup) (hs : xs ⊆ ys) :
    sumOver W xs ≤ sumOver W ys := by
  induction xs generalizing ys with
  | nil => simp [sumOver]
  | cons n xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have hm : n ∈ ys := hs (by simp)
    have he : xs ⊆ ys.erase n := by
      intro z hz
      have hne : z ≠ n := fun h => hn (h ▸ hz)
      apply (List.mem_erase_of_ne hne).mpr
      exact hs (by simp [hz])
    have bound := ih (ys.erase n) ht he
    have eqn := sum_erase W n ys hm
    change W n + sumOver W xs ≤ sumOver W ys
    omega

private noncomputable def selected (P : Nat → Prop) (X : Nat) : List Nat := by
  classical
  exact (List.range (X+1)).filter fun n => decide (U n ∧ P n)

private theorem mem_selected {n X : Nat} {P : Nat → Prop} :
    n ∈ selected P X ↔ n ≤ X ∧ U n ∧ P n := by
  classical
  simp [selected, Nat.lt_succ_iff]

noncomputable def count (P : Nat → Prop) (X : Nat) : Nat := (selected P X).length

noncomputable def shell (P : Nat → Prop) (X : Nat) : Nat :=
  ((selected P X).filter fun n => decide (X < 2*n)).length

private def kept (X n : Nat) : List Nat :=
  (children n).filter fun y => decide (y ≤ X)

/-- Closure only for edges whose two endpoints lie at or below X. -/
def ClosedBelow (P : Nat → Prop) (X : Nat) : Prop :=
  ∀ {n y}, n ≤ X → U n → P n → y ≤ X → U y → T y = n → P y

private theorem kept_bound {P : Nat → Prop} (X : Nat) (hP : ClosedBelow P X) (W : Nat → Nat) :
    sumOver W ((selected P X).flatMap (kept X)) ≤ sumOver W (selected P X) := by
  let xs := selected P X
  have hx : xs.Nodup := List.Pairwise.filter _ List.nodup_range
  have hd : (xs.flatMap (kept X)).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun n hn => List.Pairwise.filter _ (children_nodup (mem_selected.mp hn).2.1.1)
    · apply hx.imp_of_mem
      intro a b ha hb hne y hy z hz heq
      obtain ⟨_, hya⟩ := child_data (mem_selected.mp ha).2.1 (List.mem_filter.mp hy).1
      obtain ⟨_, hzb⟩ := child_data (mem_selected.mp hb).2.1 (List.mem_filter.mp hz).1
      exact hne (hya.symm.trans ((congrArg T heq).trans hzb))
  apply sum_subset W _ _ hd
  intro y hy
  obtain ⟨n, hn, hh⟩ := List.mem_flatMap.mp hy
  obtain ⟨hm, hle⟩ := List.mem_filter.mp hh
  obtain ⟨hnX, hu, hp⟩ := mem_selected.mp hn
  obtain ⟨hyu, hT⟩ := child_data hu hm
  exact mem_selected.mpr ⟨of_decide_eq_true hle, hyu, hP hnX hu hp (of_decide_eq_true hle) hyu hT⟩

private theorem sum_split (W : Nat → Nat) (n X : Nat) (hn : n ≤ X) :
    sumOver W (children n) = sumOver W (kept X n) + if X < 2*n then W (2*n) else 0 := by
  have hodd : oddChild n ≤ X := by unfold oddChild; omega
  by_cases ha : Active n <;> by_cases hd : 2*n ≤ X <;>
    simp [children, kept, sumOver, Nat.not_lt.mpr, Nat.lt_of_not_ge, *] <;> omega

/-- The sum of the missing doubling weights is the upper-shell boundary term. -/
theorem additive_bound (P : Nat → Prop) (W : Nat → Nat) (d B X : Nat) (hP : ClosedBelow P X)
    (hdrift : ∀ n, U n → W n + d ≤ sumOver W (children n))
    (hmax : ∀ n, W n ≤ B) : d * count P X ≤ B * shell P X := by
  let xs := selected P X
  have row : ∀ ys : List Nat, ys ⊆ xs →
      sumOver W ys + d*ys.length ≤ sumOver W (ys.flatMap (kept X)) +
        B*(ys.filter fun n => decide (X < 2*n)).length := by
    intro ys
    induction ys with
    | nil => simp [sumOver]
    | cons n ys ih =>
      intro hy
      have hm : n ∈ xs := hy (by simp)
      obtain ⟨hn,hu,_⟩ := mem_selected.mp hm
      have hh := hdrift n hu
      rw [sum_split W n X hn] at hh
      have ht := ih (fun _ hz => hy (List.mem_cons_of_mem n hz))
      have hb := hmax (2*n)
      by_cases hl : X < 2*n <;>
        simp [hl, List.flatMap_cons, Nat.mul_succ, sumOver] at hh ht ⊢ <;> omega
  have hall := row xs (fun _ h => h)
  have hk : sumOver W (xs.flatMap (kept X)) ≤ sumOver W xs := kept_bound X hP W
  change sumOver W xs + d*count P X ≤ sumOver W (xs.flatMap (kept X)) + B*shell P X at hall
  omega

/-- Integer potential with four units of additive surplus and maximum 20. -/
def potential (n : Nat) : Nat :=
  match n % 27 with
  | 1 | 10 | 19 => 15
  | 2 | 11 | 20 => 19
  | 4 => 10
  | 5 | 14 | 23 => 11
  | 7 | 16 | 25 => 7
  | 8 => 14
  | 13 => 13
  | 17 => 20
  | 22 => 16
  | 26 => 17
  | _ => 0

private theorem max_row (n : Nat) : potential n ≤ 20 := by
  unfold potential
  split <;> decide

/-- Checking modulo 81 resolves all three odd lifts modulo 27. -/
private theorem finite_rows : ∀ r : Fin 81, r.val % 3 ≠ 0 →
    potential r.val + 4 ≤ potential (2*r.val) +
      if Active r.val then potential (oddChild r.val) else 0 := by decide

private theorem periodic_potential {n m : Nat} (h : n % 27 = m % 27) :
    potential n = potential m := by unfold potential; rw [h]

theorem potential_drift (n : Nat) (hn : U n) :
    potential n + 4 ≤ sumOver potential (children n) := by
  let r := n % 81
  have hr : r % 3 ≠ 0 := by dsimp [r]; have := hn.2; omega
  have hc := finite_rows ⟨r, Nat.mod_lt _ (by decide)⟩ hr
  change potential r + 4 ≤ potential (2*r) + (if Active r then potential (oddChild r) else 0) at hc
  have h₀ : potential n = potential r := periodic_potential (by dsimp [r]; omega)
  have h₁ : potential (2*n) = potential (2*r) := periodic_potential (by dsimp [r]; omega)
  have h₂ : potential (oddChild n) = potential (oddChild r) := by
    apply periodic_potential
    unfold oddChild
    have hpos : 0 < r := by omega
    have hnum : 2*n-1 = (2*r-1) + 3*(54*(n/81)) := by dsimp [r] at hpos ⊢; omega
    rw [hnum, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    have hmul : 54*(n/81) = 27*(2*(n/81)) := by omega
    rw [hmul, Nat.add_mul_mod_self_left]
  have hA : Active n ↔ Active r := by unfold Active; dsimp [r]; omega
  by_cases ha : Active n
  · have hb := hA.mp ha
    simpa [sumOver, children, ha, hb, h₀, h₁, h₂] using hc
  · have hb : ¬Active r := fun h => ha (hA.mpr h)
    simpa [sumOver, children, ha, hb, h₀, h₁] using hc

/-- The one-fifth bound only needs the inverse edges retained below the cutoff. -/
theorem closed_below_five (P : Nat → Prop) (X : Nat) (hP : ClosedBelow P X) :
    count P X ≤ 5 * shell P X := by
  have h := additive_bound P potential 4 20 X hP potential_drift max_row
  omega

/-- A uniform one-fifth shell fraction for any set closed under unit predecessors. -/
theorem closed_five (P : Nat → Prop) (hP : Closed P) (X : Nat) :
    count P X ≤ 5 * shell P X := by
  exact closed_below_five P X (fun _ hu hp _ hy he => hP hu hp hy he)

/-- At least one fifth of the positive unit ancestors up to X are above X/2. -/
theorem ancestor_five (a X : Nat) :
    nu a X ≤ 5 * (nu a X - nu a (X/2)) := by
  rw [← shellCount_eq_sub]
  have hc : Closed (Anc a) := by
    intro n y _ h _ ht
    obtain ⟨k, hk⟩ := h
    exact ⟨k+1, by simpa [iter, ht] using hk⟩
  exact closed_five (Anc a) hc X

/-- The complement of the basin of 1 is closed under unit predecessors. -/
theorem exceptional_closed : Closed (fun n => ¬Anc 1 n) := by
  intro n y _ hn _ he hy
  apply hn
  obtain ⟨k,hk⟩ := hy
  cases k with
  | zero =>
    change y = 1 at hk
    subst y
    rw [← he]
    exact ⟨1, by decide⟩
  | succ k =>
    exact ⟨k, by simpa only [iter, he] using hk⟩

/-- The one-fifth bound applies directly to unit starts that never reach 1. -/
theorem exceptional_five (X : Nat) :
    count (fun n => ¬Anc 1 n) X ≤ 5 * shell (fun n => ¬Anc 1 n) X :=
  closed_five _ exceptional_closed X

#print axioms potential_drift
#print axioms additive_bound
#print axioms closed_five
#print axioms ancestor_five
#print axioms exceptional_five

end ShellFive
