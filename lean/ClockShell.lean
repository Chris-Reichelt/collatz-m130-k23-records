import ShellFive

/-! A finite deadline for the upper-half transfer, using the published
    mod-27 potential. Targets may be arbitrary predicates, including
    periodic targets. Reaching the target at time zero is allowed. -/

namespace ClockShell
open UnitAncestorShell ShellFive
local notation "U" => UnitAncestorShell.Unit

noncomputable section
open Classical

private def selected (P : Nat → Prop) (X : Nat) : List Nat :=
  (List.range (X+1)).filter fun n => decide (U n ∧ P n)

private theorem mem_selected {n X : Nat} {P : Nat → Prop} :
    n ∈ selected P X ↔ n ≤ X ∧ U n ∧ P n := by
  simp [selected, Nat.lt_succ_iff]

private theorem valid_child {n y : Nat} (hn : U n) (hy : y ∈ children n) :
    U y ∧ T y = n := by
  unfold UnitAncestorShell.Unit at hn ⊢
  by_cases h : Active n
  · simp [children,h] at hy
    rcases hy with rfl | rfl
    · simp [T]; omega
    · unfold Active at h
      have hp : oddChild n % 2 = 1 := by unfold oddChild; omega
      simp only [T, hp, ite_true]
      unfold oddChild
      omega
  · simp [children,h] at hy
    subst y; simp [T]; omega

private theorem children_distinct {n : Nat} (hn : 0 < n) : (children n).Nodup := by
  unfold children
  split <;> simp [oddChild] <;> omega

private theorem potential_max (n : Nat) : potential n ≤ 20 := by
  unfold potential
  split <;> decide

private theorem erase_mass (xs : List Nat) (y : Nat) (hy : y ∈ xs) :
    sumOver potential (xs.erase y) + potential y = sumOver potential xs := by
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

private theorem mass_subset (xs ys : List Nat) (hd : xs.Nodup) (hs : xs ⊆ ys) :
    sumOver potential xs ≤ sumOver potential ys := by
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
    have eqn := erase_mass ys n hm
    change potential n + sumOver potential xs ≤ sumOver potential ys
    omega

private def kept (X n : Nat) := (children n).filter fun y => decide (y ≤ X)

private theorem split_mass {n X : Nat} (hn : n ≤ X) :
    sumOver potential (children n) = sumOver potential (kept X n) +
      if X < 2*n then potential (2*n) else 0 := by
  have hodd : oddChild n ≤ X := by unfold oddChild; omega
  by_cases ha : Active n <;> by_cases hd : 2*n ≤ X <;>
    simp [children, kept, sumOver, Nat.not_lt.mpr, Nat.lt_of_not_ge, *] <;> omega

private theorem parent_mass (xs : List Nat) (X : Nat)
    (hxs : ∀ n ∈ xs, n ≤ X ∧ U n) :
    sumOver potential xs + 4*xs.length ≤ sumOver potential (xs.flatMap (kept X)) +
      20*(xs.filter fun n => decide (X < 2*n)).length := by
  induction xs with
  | nil => simp [sumOver]
  | cons n xs ih =>
    obtain ⟨hn,hu⟩ := hxs n (by simp)
    have hh := potential_drift n hu
    rw [split_mass hn] at hh
    have ht := ih (fun m hm => hxs m (by simp [hm]))
    have hb := potential_max (2*n)
    by_cases hl : X < 2*n <;>
      simp [hl, List.flatMap_cons, Nat.mul_succ, sumOver] at hh ht ⊢ <;> omega

private theorem mass_increase (xs : List Nat) (p q : Nat → Bool)
    (h : ∀ n, p n = true → q n = true) :
    sumOver potential (xs.filter q) + 20*(xs.filter p).length ≤
      sumOver potential (xs.filter p) + 20*(xs.filter q).length := by
  induction xs with
  | nil => simp [sumOver]
  | cons n xs ih =>
    have hm := potential_max n
    cases hp : p n <;> cases hq : q n
    all_goals first | exact False.elim (by simpa [hq] using h n hp) |
      simp [hp,hq,sumOver,Nat.mul_succ] at ih ⊢ <;> omega

/-- If Q contains P and its unit predecessors within the cutoff, then
    the upper shell of P and the new members of Q pay for all members of P. -/
theorem one_step (P Q : Nat → Prop) (X : Nat)
    (hPQ : ∀ n, P n → Q n)
    (hstep : ∀ n y, n ≤ X → U n → P n → y ≤ X → U y → T y = n → Q y) :
    6 * count P X ≤ 5 * count Q X + 5 * shell P X := by
  let xs := selected P X
  let ys := selected Q X
  have hx : xs.Nodup := List.Pairwise.filter _ List.nodup_range
  have hd : (xs.flatMap (kept X)).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · exact fun n hn => List.Pairwise.filter _ (children_distinct (mem_selected.mp hn).2.1.1)
    · apply hx.imp_of_mem
      intro a b ha hb hne y hy z hz heq
      obtain ⟨_, hya⟩ := valid_child (mem_selected.mp ha).2.1 (List.mem_filter.mp hy).1
      obtain ⟨_, hzb⟩ := valid_child (mem_selected.mp hb).2.1 (List.mem_filter.mp hz).1
      exact hne (hya.symm.trans ((congrArg T heq).trans hzb))
  have hs : xs.flatMap (kept X) ⊆ ys := by
    intro y hy
    obtain ⟨n, hn, hh⟩ := List.mem_flatMap.mp hy
    obtain ⟨hm, hle⟩ := List.mem_filter.mp hh
    obtain ⟨hnX, hu, hp⟩ := mem_selected.mp hn
    obtain ⟨hyu, hT⟩ := valid_child hu hm
    exact mem_selected.mpr ⟨of_decide_eq_true hle, hyu,
      hstep n y hnX hu hp (of_decide_eq_true hle) hyu hT⟩
  have h₁ := parent_mass xs X (fun _ hn => ⟨(mem_selected.mp hn).1,(mem_selected.mp hn).2.1⟩)
  have h₂ := mass_subset _ _ hd hs
  have h₃ : sumOver potential ys + 20*xs.length ≤ sumOver potential xs + 20*ys.length := by
    apply mass_increase
    intro n hp
    simp only [decide_eq_true_eq] at hp ⊢
    exact ⟨hp.1, hPQ n hp.2⟩
  change 6 * xs.length ≤ 5 * ys.length + 5 * (xs.filter fun n => decide (X < 2*n)).length
  omega

/-- Some time at or before t brings the start to the target set. -/
def reaches (A : Nat → Prop) (t n : Nat) := ∃ i ≤ t, A (iter i n)

private theorem reaches_mono {A : Nat → Prop} {n t u : Nat} (htu : t ≤ u) :
    reaches A t n → reaches A u n := by
  rintro ⟨i,hi,h⟩
  exact ⟨i,Nat.le_trans hi htu,h⟩

theorem deadline_step (A : Nat → Prop) (X t : Nat) :
    6 * count (reaches A t) X ≤ 5 * count (reaches A (t+1)) X + 5 * shell (reaches A t) X := by
  apply one_step
  · exact fun _ => reaches_mono (Nat.le_succ t)
  · intro n y _ _ hp _ _ he
    obtain ⟨i,hi,h⟩ := hp
    exact ⟨i+1,by omega,by simpa [iter,he] using h⟩

private theorem shell_mono {P Q : Nat → Prop} (X : Nat) (h : ∀ n, P n → Q n) :
    shell P X ≤ shell Q X := by
  let f := fun n => decide (X < 2*n)
  change ((selected P X).filter f).length ≤ ((selected Q X).filter f).length
  have hd : (selected P X).Nodup := List.Pairwise.filter _ List.nodup_range
  apply List.Nodup.length_le_of_subset (List.Pairwise.filter f hd)
  intro n hn
  obtain ⟨hn,hf⟩ := List.mem_filter.mp hn
  obtain ⟨hb,hu,hp⟩ := mem_selected.mp hn
  exact List.mem_filter.mpr ⟨mem_selected.mpr ⟨hb,hu,h n hp⟩,hf⟩

private theorem count_le (P : Nat → Prop) (X : Nat) : count P X ≤ X := by
  have hd : (selected P X).Nodup := List.Pairwise.filter _ List.nodup_range
  have hs : selected P X ⊆ (List.range X).map Nat.succ := by
    intro n hn
    obtain ⟨hb,hu,_⟩ := mem_selected.mp hn
    have hp := hu.1
    apply List.mem_map.mpr
    exact ⟨n-1,List.mem_range.mpr (by omega),by omega⟩
  change (selected P X).length ≤ X
  simpa using hd.length_le_of_subset hs

private theorem gap_of_steps (N : Nat → Nat) (k s : Nat)
    (hb : ∀ i < k, 6*N i ≤ 5*N (i+1) + 5*s) :
    6^k*(N 0-5*s) ≤ 5^k*(N k-5*s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have last := hb k (Nat.lt_succ_self _)
    have step : 6 * (N k - 5*s) ≤ 5 * (N (k+1) - 5*s) := by omega
    have prev := ih (fun i hi => hb i (by omega))
    calc
      6^(k+1)*(N 0-5*s) = 6*(6^k*(N 0-5*s)) := by rw [Nat.pow_succ']; ac_rfl
      _ ≤ 6*(5^k*(N k-5*s)) := Nat.mul_le_mul_left _ prev
      _ = 5^k*(6*(N k-5*s)) := by ac_rfl
      _ ≤ 5^k*(5*(N (k+1)-5*s)) := Nat.mul_le_mul_left _ step
      _ = 5^(k+1)*(N (k+1)-5*s) := by rw [Nat.pow_succ']; ac_rfl

/-- If the shell at the final deadline contains at most s starts,
    the excess over 5s grows by at least 6/5 per additional step. -/
theorem deadline_gap (A : Nat → Prop) (X t k s : Nat)
    (h : shell (reaches A (t+k)) X ≤ s) :
    6^k * (count (reaches A t) X - 5*s) ≤
    5^k * (count (reaches A (t+k)) X - 5*s) := by
  apply gap_of_steps (fun i => count (reaches A (t+i)) X)
  intro i hi
  have hs : shell (reaches A (t+i)) X ≤ s :=
    Nat.le_trans (shell_mono X (fun _ => reaches_mono (by omega : t+i ≤ t+k))) h
  have last := deadline_step A X (t+i)
  simp only [Nat.add_assoc] at last
  omega

/-- An exact integer criterion for exceeding any proposed shell count s. -/
theorem deadline_threshold (A : Nat → Prop) (X t k s : Nat)
    (h : 5^k*(X-5*s) < 6^k*(count (reaches A t) X-5*s)) :
    s < shell (reaches A (t+k)) X := by
  apply Nat.lt_of_not_ge
  intro hs
  have g := deadline_gap A X t k s hs
  have hb := Nat.mul_le_mul_left (5^k)
    (Nat.sub_le_sub_right (count_le (reaches A (t+k)) X) (5*s))
  omega

/-- For any deadline extension with (6/5)^k>X, the final upper shell
    accounts for at least one fifth of the original whole-cutoff count. -/
theorem deadline_five (A : Nat → Prop) (X t k : Nat) (h : 5^k*X < 6^k) :
    count (reaches A t) X ≤ 5*shell (reaches A (t+k)) X := by
  let s := shell (reaches A (t+k)) X
  change count (reaches A t) X ≤ 5*s
  apply Nat.le_of_not_gt
  intro hsmall
  have hp : 1 ≤ count (reaches A t) X - 5*s := by omega
  have hu := Nat.mul_le_mul_left (5^k) (Nat.sub_le X (5*s))
  have hl := Nat.mul_le_mul_left (6^k) hp
  rw [Nat.mul_one] at hl
  have hc := deadline_threshold A X t k s (by omega)
  exact Nat.lt_irrefl s hc

private theorem four_bit_budget (X : Nat) : 5^(4*(X.log2+1))*X < 6^(4*(X.log2+1)) := by
  let b := X.log2+1
  have hx : X < 2^b := by
    by_cases h : X = 0
    · subst X; decide
    · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)
  have hmult := Nat.mul_lt_mul_of_pos_left hx (Nat.pow_pos (n := 4*b) (by decide : 0 < 5))
  have hpow : 5^(4*b)*2^b ≤ 6^(4*b) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) b
  exact Nat.lt_of_lt_of_le hmult hpow

/-- Explicit logarithmic slack. This statement includes t=0 and X=0. -/
theorem four_bits (A : Nat → Prop) (X t : Nat) :
    count (reaches A t) X ≤ 5*shell (reaches A (t+4*(X.log2+1))) X :=
  deadline_five A X t _ (four_bit_budget X)

/-- The successful path, including its endpoints, stays strictly above floor F. -/
def above (F : Nat) (A : Nat → Prop) (t n : Nat) : Prop :=
  ∃ i ≤ t, A (iter i n) ∧ ∀ j ≤ i, F < iter j n

/-- Unit starts at or below the floor whose next step lies above it. -/
noncomputable def boundary (F : Nat) := count (fun y => F < T y) F

private theorem above_mono {F n t u : Nat} {A : Nat → Prop} (h : t ≤ u) :
    above F A t n → above F A u n := by
  rintro ⟨i,hi,ha,hf⟩
  exact ⟨i,by omega,ha,hf⟩

private theorem count_union (P Q : Nat → Prop) (X : Nat) :
    count (fun n => P n ∨ Q n) X ≤ count P X + count Q X := by
  change (selected _ X).length ≤ (selected P X).length + (selected Q X).length
  rw [← List.length_append]
  have hd : (selected (fun n => P n ∨ Q n) X).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  apply hd.length_le_of_subset
  intro n hn
  obtain ⟨hb,hu,hp | hq⟩ := mem_selected.mp hn
  · exact List.mem_append_left _ (mem_selected.mpr ⟨hb,hu,hp⟩)
  · exact List.mem_append_right _ (mem_selected.mpr ⟨hb,hu,hq⟩)

private theorem boundary_at (F X : Nat) :
    count (fun y => y ≤ F ∧ F < T y) X ≤ boundary F := by
  have hd : (selected (fun y => y ≤ F ∧ F < T y) X).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  change (selected _ X).length ≤ (selected _ F).length
  apply hd.length_le_of_subset
  intro n hn
  obtain ⟨_,hu,hb,hT⟩ := mem_selected.mp hn
  exact mem_selected.mpr ⟨hb,hu,hT⟩

theorem above_step (A : Nat → Prop) (F X t : Nat) :
    6*count (above F A t) X ≤
    5*count (above F A (t+1)) X + 5*(shell (above F A t) X + boundary F) := by
  let leak := fun y => y ≤ F ∧ F < T y
  have step := one_step (above F A t) (fun y => above F A (t+1) y ∨ leak y) X
    (fun _ h => Or.inl (above_mono (Nat.le_succ t) h)) (by
      intro n y _ _ hn _ _ he
      obtain ⟨i,hi,ha,hf⟩ := hn
      by_cases hy : F < y
      · left
        refine ⟨i+1,by omega,by simpa [iter, he] using ha,?_⟩
        intro j hj
        cases j with
        | zero => exact hy
        | succ j => simpa [iter,he] using hf j (by omega)
      · right
        exact ⟨by omega,by simpa only [he,iter] using hf 0 (Nat.zero_le _)⟩)
  have hsum := count_union (above F A (t+1)) leak X
  have hb : count leak X ≤ boundary F := boundary_at F X
  omega

/-- Exact gap criterion when hitting a target before crossing a lower floor. -/
theorem above_threshold (A : Nat → Prop) (F X t k s : Nat)
    (h : 5^k*(X-5*(s+boundary F)) < 6^k*(count (above F A t) X-5*(s+boundary F))) :
    s < shell (above F A (t+k)) X := by
  apply Nat.lt_of_not_ge
  intro hs
  have hg := gap_of_steps (fun i => count (above F A (t+i)) X) k (s+boundary F) (by
    intro i hi
    have sm : shell (above F A (t+i)) X ≤ s :=
      Nat.le_trans (shell_mono X (fun _ => above_mono (by omega : t+i ≤ t+k))) hs
    have last := above_step A F X (t+i)
    simp only [Nat.add_assoc] at last
    omega)
  have hb := Nat.mul_le_mul_left (5^k)
    (Nat.sub_le_sub_right (count_le (above F A (t+k)) X) (5*(s+boundary F)))
  simp only [Nat.add_zero] at hg
  omega

/-- Clocked upper-half transfer for paths staying above F, with the exact
    number of possible lower boundary entrances as the additive error. -/
theorem above_five (A : Nat → Prop) (F X t k : Nat) (hk : 5^k*X < 6^k) :
    count (above F A t) X ≤ 5*(shell (above F A (t+k)) X + boundary F) := by
  let s := shell (above F A (t+k)) X
  change count (above F A t) X ≤ 5*(s+boundary F)
  apply Nat.le_of_not_gt
  intro hsmall
  have hp : 1 ≤ count (above F A t) X - 5*(s+boundary F) := by omega
  have hu := Nat.mul_le_mul_left (5^k) (Nat.sub_le X (5*(s+boundary F)))
  have hl := Nat.mul_le_mul_left (6^k) hp
  rw [Nat.mul_one] at hl
  have hc := above_threshold A F X t k s (by omega)
  exact Nat.lt_irrefl s hc

theorem above_four_bits (A : Nat → Prop) (F X t : Nat) :
    count (above F A t) X ≤
    5*(shell (above F A (t+4*(X.log2+1))) X + boundary F) :=
  above_five A F X t _ (four_bit_budget X)

#print axioms one_step
#print axioms deadline_threshold
#print axioms four_bits
#print axioms above_threshold
#print axioms above_four_bits
end
end ClockShell
