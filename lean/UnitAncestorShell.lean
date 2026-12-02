import Init

/-!
An unconditional bound on unit ancestors in an upper dyadic half.
We use the shortcut Collatz map. All counts are over natural numbers.
-/

namespace UnitAncestorShell

def T (n : Nat) : Nat :=
  if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => iter k (T n)

def Anc (a n : Nat) : Prop := ∃ k, iter k n = a

def Unit (n : Nat) : Prop := 0 < n ∧ n % 3 ≠ 0

private theorem iter_add (i j n : Nat) : iter (i + j) n = iter i (iter j n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact ih (T n)

private theorem anc_trans {a b n : Nat} (ha : Anc a b) (hb : Anc b n) : Anc a n := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  exact ⟨i + j, by rw [iter_add, hj, hi]⟩

private theorem even_step (n : Nat) : T (2*n) = n := by
  simp [T, Nat.mul_mod_right]

private theorem even_iter (i n : Nat) : iter i (2^i*n) = n := by
  induction i with
  | zero => simp [iter]
  | succ i ih => simpa only [Nat.pow_succ', Nat.mul_assoc, iter, even_step] using ih

/-- Delay until the first active residue (2 or 8 modulo 9). -/
def delay (n : Nat) : Nat :=
  if n % 9 = 2 ∨ n % 9 = 8 then 0
  else if n % 9 = 1 ∨ n % 9 = 4 then 1
  else if n % 9 = 5 then 2 else 3

def oddParent (n : Nat) : Nat := (2 * 2^(delay n) * n - 1) / 3

theorem oddParent_spec {n : Nat} (hn : Unit n) :
    delay n < 4 ∧ Unit (oddParent n) ∧ oddParent n % 2 = 1 ∧
    3 * oddParent n < 16 * n ∧ T (oddParent n) = 2^(delay n) * n := by
  obtain ⟨hp, hu⟩ := hn
  have hr : n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 4 ∨
      n % 9 = 5 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases hr with h | h | h | h | h | h <;>
    simp [delay, oddParent, Unit, T, h] <;> split <;> omega

theorem oddParent_reaches {n : Nat} (hn : Unit n) :
    iter (delay n + 1) (oddParent n) = n := by
  change iter (delay n) (T (oddParent n)) = n
  rw [(oddParent_spec hn).2.2.2.2, even_iter]

private theorem dyadic_lift (X w : Nat) (hw : Unit w) (hX : w ≤ X) :
    ∃ i, X < 2 * (2^i*w) ∧ 2^i*w ≤ X ∧ Unit (2^i*w) := by
  by_cases h : X < 2*w
  · exact ⟨0, by simpa using h, by simpa using hX, by simpa using hw⟩
  · have h2 : Unit (2*w) := by unfold Unit at *; omega
    obtain ⟨i, hi, hle, hu⟩ := dyadic_lift X (2*w) h2 (by omega)
    exact ⟨i+1, by simpa [Nat.pow_succ, Nat.mul_assoc] using hi,
      by simpa [Nat.pow_succ, Nat.mul_assoc] using hle,
      by simpa [Nat.pow_succ, Nat.mul_assoc] using hu⟩
termination_by X - w
decreasing_by obtain ⟨hw, _⟩ := hw; omega

private theorem odd_basis_unique (i j w v : Nat) (hw : w % 2 = 1) (hv : v % 2 = 1)
    (h : 2^i*w = 2^j*v) : w = v := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at h
      omega
  | succ i ih =>
    cases j with
    | zero =>
      simp only [Nat.pow_zero, Nat.one_mul, Nat.pow_succ', Nat.mul_assoc] at h
      omega
    | succ j =>
      apply ih j
      simp only [Nat.pow_succ', Nat.mul_assoc] at h
      omega


private noncomputable def liftExponent (X w : Nat) : Nat := by
  classical
  exact if h : Unit w ∧ w ≤ X then (dyadic_lift X w h.1 h.2).choose else 0

private theorem liftExponent_spec (X w : Nat) (hw : Unit w) (hX : w ≤ X) :
    let y := 2^(liftExponent X w)*w
    X < 2*y ∧ y ≤ X ∧ Unit y := by
  classical
  simpa [liftExponent, hw, hX] using (dyadic_lift X w hw hX).choose_spec

private noncomputable def slot (X n : Nat) : Nat × Nat :=
  (2^(liftExponent X (oddParent n))*(oddParent n), delay n)

private theorem slot_inj {X n m : Nat} (hn : Unit n) (hm : Unit m)
    (h : slot X n = slot X m) : n = m := by
  have hy := congrArg Prod.fst h
  have hj : delay n = delay m := congrArg Prod.snd h
  have hw := odd_basis_unique _ _ _ _
    (oddParent_spec hn).2.2.1 (oddParent_spec hm).2.2.1 hy
  have hn' := oddParent_reaches hn
  have hm' := oddParent_reaches hm
  rw [hw, hj] at hn'
  exact hn'.symm.trans hm'

private noncomputable def members (a X : Nat) : List Nat := by
  classical
  exact (List.range (X+1)).filter fun n => decide (Unit n ∧ Anc a n)

private theorem mem_members {a X n : Nat} :
    n ∈ members a X ↔ n ≤ X ∧ Unit n ∧ Anc a n := by
  classical
  simp [members, Nat.lt_succ_iff]

private noncomputable def shell (a X : Nat) : List Nat :=
  (members a X).filter fun n => decide (X < 2*n)

private def slots (ys : List Nat) : List (Nat × Nat) :=
  ys.flatMap fun y => [(y, 0), (y, 1), (y, 2), (y, 3)]

private theorem mem_slots {ys : List Nat} {y j : Nat} (hy : y ∈ ys) (hj : j < 4) :
    (y,j) ∈ slots ys := by
  apply List.mem_flatMap.mpr
  refine ⟨y, hy, ?_⟩
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases h with h | h | h | h <;> simp [h]

private theorem slots_length (ys : List Nat) : (slots ys).length = 4 * ys.length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp [slots, List.flatMap_cons] at ih ⊢
    omega

private theorem slot_valid {a X Y n : Nat} (hscale : 16*Y ≤ 3*X+3) (hn : n ∈ members a Y) :
    slot X n ∈ slots (shell a X) := by
  obtain ⟨hnX, hu, ha⟩ := mem_members.mp hn
  obtain ⟨hj, hw, _, hsize, _⟩ := oddParent_spec hu
  have hwX : oddParent n ≤ X := by omega
  let i := liftExponent X (oddParent n)
  have hs := liftExponent_spec X (oddParent n) hw hwX
  have hp : Anc n (oddParent n) := ⟨delay n + 1, oddParent_reaches hu⟩
  have hy : Anc (oddParent n) (2^i*oddParent n) := ⟨i, even_iter i _⟩
  apply mem_slots (ys := shell a X) (y := 2^i*oddParent n) (j := delay n) _ hj
  exact List.mem_filter.mpr ⟨mem_members.mpr ⟨hs.2.1, hs.2.2, anc_trans ha (anc_trans hp hy)⟩,
    decide_eq_true hs.1⟩

private theorem inject_length_le {α β : Type} (f : α → β)
    (xs : List α) (ys : List β) (hd : xs.Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (hm : ∀ x ∈ xs, f x ∈ ys) : xs.length ≤ ys.length := by
  have hmap : (xs.map f).Nodup :=
    List.pairwise_map.mpr (hd.imp_of_mem fun hx hy hne heq => hne (hi _ hx _ hy heq))
  have hsub : xs.map f ⊆ ys := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact hm a ha
  simpa using hmap.length_le_of_subset hsub

/-- Number of positive unit ancestors of a up to and including X. -/
noncomputable def nu (a X : Nat) : Nat := (members a X).length

/-- Number of positive unit ancestors of a in (X/2, X]. -/
noncomputable def shellCount (a X : Nat) : Nat := (shell a X).length

private theorem members_nodup (a X : Nat) : (members a X).Nodup := by
  classical
  unfold members
  exact List.Pairwise.filter _ List.nodup_range

/-- Splitting the cumulative count at the lower endpoint of the shell. -/
theorem shellCount_eq_sub (a X : Nat) : shellCount a X = nu a X - nu a (X/2) := by
  let p := fun n : Nat => decide (X < 2*n)
  let ys := (members a X).filter fun n => !(p n)
  have hperm : ys.Perm (members a (X/2)) := by
    apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ (members_nodup a X))
      (members_nodup a (X/2))).mpr
    intro n
    simp only [p, List.mem_filter, mem_members, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨⟨_, hu, ha⟩, hlo⟩
      exact ⟨by omega, hu, ha⟩
    · rintro ⟨hlo, hu, ha⟩
      exact ⟨⟨by omega, hu, ha⟩, by omega⟩
  have hpart := (List.filter_append_perm p (members a X)).length_eq
  change ((members a X).filter p ++ ys).length = (members a X).length at hpart
  rw [List.length_append, hperm.length_eq] at hpart
  change ((members a X).filter p).length = (members a X).length - (members a (X/2)).length
  omega

/-- A rounded form that also covers the floor cutoffs of the real-variable bound. -/
theorem dyadic_shell_bound_of_scale (a X Y : Nat) (hscale : 16*Y ≤ 3*X+3) :
    nu a Y ≤ 4 * shellCount a X := by
  classical
  have h := inject_length_le (slot X) (members a Y) (slots (shell a X)) (members_nodup a Y)
    (fun _ hn _ hm => slot_inj (mem_members.mp hn).2.1 (mem_members.mp hm).2.1)
    (fun _ hn => slot_valid hscale hn)
  simpa [nu, shellCount, slots_length] using h

/-- At least one quarter of the count up to 3X/16 is present in the upper dyadic half. -/
theorem dyadic_shell_bound (a X : Nat) :
    nu a (3*X/16) ≤ 4 * (nu a X - nu a (X/2)) := by
  rw [← shellCount_eq_sub]
  exact dyadic_shell_bound_of_scale a X _ (by omega)

private theorem mem_shell {a X n : Nat} :
    n ∈ shell a X ↔ n ≤ X ∧ Unit n ∧ Anc a n ∧ X < 2*n := by
  simp [shell, mem_members, and_assoc]

/-- Doubling injects the preceding dyadic shell into the current one. -/
theorem shellCount_half_le (a X : Nat) : shellCount a (X/2) ≤ shellCount a X := by
  have hmap : ∀ n ∈ shell a (X/2), 2*n ∈ shell a X := by
    intro n hn
    obtain ⟨hupp, ⟨hpos, hunit⟩, ha, hlow⟩ := mem_shell.mp hn
    have hstep : Anc n (2*n) := ⟨1, even_step n⟩
    exact mem_shell.mpr ⟨by omega, ⟨by omega, by omega⟩, anc_trans ha hstep, by omega⟩
  exact inject_length_le (fun n => 2*n) _ _ (List.Pairwise.filter _ (members_nodup _ _))
    (fun _ _ _ _ heq => by omega) hmap

private theorem nu_mono (a : Nat) {X Y : Nat} (h : X ≤ Y) : nu a X ≤ nu a Y := by
  apply (members_nodup a X).length_le_of_subset
  intro n hn
  obtain ⟨hle, hh⟩ := mem_members.mp hn
  exact mem_members.mpr ⟨Nat.le_trans hle h, hh⟩

private theorem nu_split (a X : Nat) : nu a X = shellCount a X + nu a (X/2) := by
  have h := shellCount_eq_sub a X
  have hm := nu_mono a (X := X/2) (Y := X) (by omega)
  omega

/-- At least one seventh of all unit ancestors up to X are in its upper dyadic half. -/
theorem cumulative_le_seven_shell (a X : Nat) :
    nu a X ≤ 7 * (nu a X - nu a (X/2)) := by
  have h₀ := nu_split a X
  have h₁ := nu_split a (X/2)
  have h₂ := nu_split a (X/2/2)
  have m₁ := shellCount_half_le a X
  have m₂ := shellCount_half_le a (X/2)
  have h₃ := dyadic_shell_bound_of_scale a X (X/2/2/2) (by omega)
  rw [← shellCount_eq_sub]
  omega

#print axioms dyadic_shell_bound_of_scale
#print axioms shellCount_eq_sub
#print axioms dyadic_shell_bound
#print axioms cumulative_le_seven_shell

end UnitAncestorShell
