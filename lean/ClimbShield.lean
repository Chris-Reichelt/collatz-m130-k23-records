import UnitAncestorShell

/-! Two-sided smaller-source obstruction at every stage of a pure odd climb. -/
namespace ClimbShield
open UnitAncestorShell

def odds : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => odds k (T n) + n%2

private theorem odds_le (k n : Nat) : odds k n ≤ k := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih => simp only [odds]; have := ih (T n); omega

private theorem step_eq (n : Nat) :
    2*T n = (if n%2=1 then 3*n+1 else n) := by
  by_cases h : n%2=1 <;> simp [T,h] <;> omega

private theorem bounds (k n : Nat) :
    3^(odds k n)*n ≤ 2^k*iter k n ∧
    2^k*(iter k n+1) ≤ 3^(odds k n)*n + 3^k := by
  induction k generalizing n with
  | zero => simp [odds,iter]
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih (T n)
    have lo' := Nat.mul_le_mul_left 2 lo
    have hi' := Nat.mul_le_mul_left 2 hi
    have hp := Nat.pow_le_pow_right (by decide : 0<3) (odds_le k (T n))
    have st := step_eq n
    by_cases h : n%2=1
    · simp [h] at st
      have scaled := congrArg (fun z => 3^(odds k (T n))*z) st
      simp [odds,iter,h,Nat.pow_succ]
      constructor <;> grind only
    · have h' : n%2=0 := by omega
      simp [h] at st
      have scaled := congrArg (fun z => 3^(odds k (T n))*z) st
      simp [odds,iter,h',Nat.pow_succ]
      constructor <;> grind only

private theorem all_odd (k n : Nat) (ho : odds k n=k) :
    2^k*(iter k n+1)=3^k*(n+1) := by
  induction k generalizing n with
  | zero => simp [iter]
  | succ k ih =>
    have hs := odds_le k (T n)
    simp only [odds] at ho
    have hp : n%2=1 := by omega
    have hh := ih (T n) (by omega)
    have st := step_eq n
    simp [hp] at st
    have scaled := congrArg (fun z => 3^k*z) st
    have twice := congrArg (fun z => 2*z) hh
    simp [iter,Nat.pow_succ]
    grind only

private theorem translate (k n h : Nat) :
    iter k (n+2^k*h) = iter k n + 3^(odds k n)*h ∧
    odds k (n+2^k*h) = odds k n := by
  induction k generalizing n h with
  | zero => simp [iter,odds]
  | succ k ih =>
    have eq : 2^(k+1)*h = 2*(2^k*h) := by rw [Nat.pow_succ']; ac_rfl
    have parity : (n+2^(k+1)*h)%2=n%2 := by rw [eq]; omega
    have sy := step_eq (n+2^(k+1)*h)
    have sn := step_eq n
    by_cases hp : n%2=1
    · simp [parity,hp] at sy sn
      have H : T (n+2^(k+1)*h)=T n+2^k*(3*h) := by
        rw [eq] at sy ⊢
        have re : 2^k*(3*h)=3*(2^k*h) := by ac_rfl
        rw [re]; omega
      obtain ⟨hi,ho⟩ := ih (T n) (3*h)
      simp only [iter,odds,parity,H,hi,ho,hp]
      simp [Nat.pow_succ,Nat.mul_assoc]
    · have hz : n%2=0 := by omega
      simp [parity,hp] at sy sn
      have H : T (n+2^(k+1)*h)=T n+2^k*h := by rw [eq] at sy ⊢; omega
      obtain ⟨hi,ho⟩ := ih (T n) h
      simp [iter,odds,parity,hz,H,hi,ho]

private theorem preimage_ceiling (k n h : Nat) (hn : n ≤ 2^k*h) :
    iter k n ≤ 3^(odds k n)*h := by
  induction k generalizing n h with
  | zero => simpa [iter,odds] using hn
  | succ k ih =>
    have st := step_eq n
    have eq : 2^(k+1)*h=2*(2^k*h) := by rw [Nat.pow_succ']; ac_rfl
    rw [eq] at hn
    by_cases hp : n%2=1
    · simp [hp] at st
      have q : T n ≤ 2^k*(3*h) := by
        have re : 2^k*(3*h)=3*(2^k*h) := by ac_rfl
        rw [re]; omega
      simpa [iter,odds,hp,Nat.pow_succ,Nat.mul_assoc] using ih (T n) (3*h) q
    · have hz : n%2=0 := by omega
      simp [hp] at st
      simpa [iter,odds,hz] using ih (T n) h (by omega)

private theorem one_or_two (k : Nat) : iter k 1=1 ∨ iter k 1=2 := by
  have H : ∀ k, (iter k 1=1 ∨ iter k 1=2) ∧ (iter k 2=1 ∨ iter k 2=2) := by
    intro k
    induction k with
    | zero => simp [iter]
    | succ k ih => exact ⟨ih.2,ih.1⟩
  exact (H k).1

private theorem iter_split (e i n : Nat) : iter (e+i) n = iter i (iter e n) := by
  induction e generalizing n with
  | zero => simp [iter]
  | succ e ih => rw [Nat.succ_add]; exact ih (T n)

private theorem odds_split (e i n : Nat) : odds (e+i) n = odds e n + odds i (iter e n) := by
  induction e generalizing n with
  | zero => simp [iter,odds]
  | succ e ih => rw [Nat.succ_add]; simp [odds,iter,ih]; omega

private theorem long_meeting (e i m y h : Nat) (hm : 0<m)
    (hheight : 2^i*(iter i (iter e y)+1)=3^i*(m+1))
    (hdiv : 3^(odds e y)*3^(odds i (iter e y))*h=3^i*(m-1)) :
    m ≤ y := by
  let v := iter e y
  let A := 3^(odds e y)
  let B := 3^(odds i v)
  let C := 3^i
  let P := 2^e
  have cpos : 0<C := Nat.pow_pos (by decide)
  have bpos : 0<B := Nat.pow_pos (by decide)
  have ipos := Nat.two_pow_pos i
  have ppos := Nat.two_pow_pos e
  change A*B*h=C*(m-1) at hdiv
  change 2^i*(iter i v+1)=C*(m+1) at hheight
  have diff : C*(m+1)=C*(m-1)+2*C := by
    have he : m+1=(m-1)+2 := by omega
    rw [he,Nat.mul_add]; grind only
  obtain ⟨lo,hi⟩ := bounds i v
  change B*v ≤ 2^i*iter i v at lo
  change 2^i*(iter i v+1) ≤ B*v+C at hi
  have hv : A*h<v := by
    apply Nat.lt_of_not_ge; intro bad
    have le := Nat.mul_le_mul_left B bad
    grind only
  have hy : P*h<y := by
    apply Nat.lt_of_not_ge; intro bad
    exact (Nat.not_le_of_lt hv) (preimage_ceiling e y h bad)
  let b := y-P*h
  have hb : 1 ≤ b := by dsimp [b]; omega
  have rep : b+2^e*h=y := by change b+P*h=y; dsimp [b]; omega
  obtain ⟨hv',ha⟩ := translate e b h
  rw [rep] at hv' ha
  let u := iter e b
  have hu : v=u+A*h := by simpa only [← ha] using hv'
  have bu := congrArg (fun z => B*z) hu
  have wl : C ≤ B*u := by grind only
  have wh : B*u+2^i ≤ 2*C := by grind only
  have abase : A*b ≤ P*u := by
    have hh := (bounds e b).1
    simpa only [← ha] using hh
  have slope : A*B ≤ P*C := by
    by_cases unit : b=1
    · have small : u≤2 := by
        rcases one_or_two e with h1|h2
        · simp [u,unit,h1]
        · simp [u,unit,h2]
      have same : odds i v=i := by
        have hle := odds_le i v
        apply Nat.le_antisymm hle
        apply Nat.le_of_not_gt; intro bad
        have three := Nat.pow_le_pow_right (by decide : 0<3) (by omega : odds i v+1≤i)
        have two := Nat.mul_le_mul_left B small
        change 3^(odds i v) * 3 ≤ C at three
        change B * 3 ≤ C at three
        omega
      have BC : B=C := by simp [B,C,same]
      have all := all_odd i v same
      change 2^i*(iter i v+1)=C*(v+1) at all
      have veq := Nat.eq_of_mul_eq_mul_left cpos (all.symm.trans hheight)
      have hA : A*h=m-1 := by
        apply Nat.eq_of_mul_eq_mul_left cpos
        rw [BC] at hdiv
        simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hdiv
      have ue : u=1 := by omega
      rw [unit,ue,Nat.mul_one,Nat.mul_one] at abase
      rw [BC]
      exact Nat.mul_le_mul_right _ abase
    · have hb2 : 2 ≤ b := by omega
      have l₀ := Nat.mul_le_mul_left (A*B) hb2
      have l₁ := Nat.mul_le_mul_left B abase
      have w := Nat.mul_le_mul_left P (by omega : B*u ≤ 2*C)
      grind only
  have hlast := Nat.mul_le_mul_right h slope
  have last : m-1 ≤ P*h := by
    apply Nat.le_of_mul_le_mul_left (c:=C) _ cpos
    grind only
  omega

private theorem growth (j i y : Nat) (h : j≤i) :
    2^i*(iter j y+1) ≤ 3^i*(y+1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have hi := (bounds j y).2
  have hl := Nat.mul_le_mul_right y
    (Nat.pow_le_pow_right (by decide : 0<3) (odds_le j y))
  have one : 2^j*(iter j y+1)≤3^j*(y+1) := by grind only
  have x := Nat.mul_le_mul_left (2^d) one
  have y' := Nat.mul_le_mul_right (3^j*(y+1)) (Nat.pow_le_pow_left (by decide : 2≤3) d)
  rw [Nat.pow_add,Nat.pow_add]
  grind only

/-- When m is 1 modulo 3^d, every position i in an initial all-odd
    climb of m resists coalescence with a smaller source along any
    route with at most i+d odd steps. Even steps have no budget. -/
theorem coupled_shield (m d i j y : Nat) (hm : 0<m) (htrit : 3^d ∣ m-1)
    (hclimb : odds i m=i) (hmeet : iter j y=iter i m)
    (hbudget : odds j y≤i+d) : m≤y := by
  have ht := all_odd i m hclimb
  rw [← hmeet] at ht
  by_cases hlen : j≤i
  · have g := growth j i y hlen
    rw [ht] at g
    have := Nat.le_of_mul_le_mul_left g (Nat.pow_pos (by decide : 0<3))
    omega
  · let e := j-i
    have je : j=e+i := by dsimp [e]; omega
    rw [je,iter_split] at ht
    rw [je,odds_split] at hbudget
    obtain ⟨c,hc⟩ := htrit
    obtain ⟨w,hw⟩ := Nat.pow_dvd_pow 3 hbudget
    apply long_meeting e i m y (w*c) hm ht
    rw [Nat.pow_add] at hw
    rw [Nat.pow_add] at hw
    rw [hc]
    have eq := congrArg (fun n => n*c) hw
    simpa only [Nat.mul_assoc] using eq.symm

/-- Divisibility by 2^t of m+1 forces t initial odd shortcut steps. -/
theorem climb_from_power (t u : Nat) (hu : 0<u) : odds t (2^t*u-1)=t := by
  induction t generalizing u with
  | zero => simp [odds]
  | succ t ih =>
    have pos := Nat.mul_pos (Nat.two_pow_pos t) hu
    have eq : 2^(t+1)*u=2*(2^t*u) := by rw [Nat.pow_succ']; ac_rfl
    have p : (2^(t+1)*u-1)%2=1 := by rw [eq]; omega
    have hstep : T (2^(t+1)*u-1)=2^t*(3*u)-1 := by
      have st := step_eq (2^(t+1)*u-1)
      simp only [p,ite_true] at st
      rw [eq] at st ⊢
      have re : 2^t*(3*u)=3*(2^t*u) := by ac_rfl
      rw [re]; omega
    simp only [odds,p,hstep]
    rw [ih (3*u) (by omega)]

/-- Exact two-congruence criterion, uniformly at every position through t. -/
theorem congruence_shield (m d t : Nat) (hm : 0<m) (h2 : 2^t ∣ m+1)
    (h3 : 3^d ∣ m-1) (i j y : Nat) (hi : i≤t)
    (hmeet : iter j y=iter i m) (hbudget : odds j y≤i+d) : m≤y := by
  obtain ⟨u,hu⟩ := h2
  have hpos : 0<u := by
    by_cases h : u=0
    · simp [h] at hu
    · omega
  have rep : 2^t*u-1=m := by omega
  have hc := climb_from_power t u hpos
  rw [rep] at hc
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hi
  subst t
  rw [odds_split] at hc
  have ha := odds_le s (iter i m)
  have hb := odds_le i m
  exact coupled_shield m d i j y hm h3 (by omega) hmeet hbudget

/-- The true gain multiplied by its positive source is at most the endpoint. -/
theorem path_lower (j u : Nat) : 3^(odds j u)*u ≤ 2^j*iter j u := (bounds j u).1

#print axioms congruence_shield
end ClimbShield
