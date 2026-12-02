import ClimbShield

namespace GainLocalization
open UnitAncestorShell ClimbShield

/-- The source of an actual shortcut path of gain at least v^(2/3)
    must have cube at most v. No bound on its travel time is assumed. -/
theorem source_cube_le (j u v : Nat) (_hu : 0<u) (hv : 0<v)
    (hpath : iter j u=v)
    (hgain : 3^(3*odds j u) ≥ v^2*2^(3*j)) :
    u^3≤v := by
  have lower := path_lower j u
  rw [hpath] at lower
  have cubes := Nat.pow_le_pow_left lower 3
  rw [Nat.mul_pow,Nat.mul_pow] at cubes
  have e3 : 3^(3*odds j u) = (3^(odds j u))^3 := by rw [Nat.mul_comm 3 (odds j u),Nat.pow_mul]
  have e2 : 2^(3*j) = (2^j)^3 := by rw [Nat.mul_comm 3 j,Nat.pow_mul]
  rw [e3,e2] at hgain
  have scaled := Nat.mul_le_mul_right (u^3) hgain
  have h : ((2^j)^3*v^2)*u^3 ≤ ((2^j)^3*v^2)*v := by
    calc
      ((2^j)^3*v^2)*u^3 = (v^2*(2^j)^3)*u^3 := by ac_rfl
      _ ≤ (3^(odds j u))^3*u^3 := scaled
      _ ≤ (2^j)^3*v^3 := cubes
      _ = ((2^j)^3*v^2)*v := by rw [show v^3=v^2*v by rfl]; ac_rfl
  exact Nat.le_of_mul_le_mul_left h (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.pow_pos hv))

#print axioms source_cube_le
end GainLocalization
