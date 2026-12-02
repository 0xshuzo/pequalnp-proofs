import PEqualNP.Defs
namespace PEqualNP.Outside.QuadraticTail238
/-- Geometric raw-moment tails cannot obey a nongeometric three-step price. -/
theorem geometric {K : Type*} [Field K] (A B U V c d e : K)
    (price : d^2 ≠ c*e) (d0 : c≠0) (d1 : d≠0)
    (active : A≠0 ∨ B≠0)
    (h0 : U=c*V) (h1 : A*U=d*(B*V)) (h2 : A^2*U=e*(B^2*V)) :
    U=0 ∧ V=0 := by
  by_cases z : V=0
  · simp [h0,z]
  have first : A*c=d*B := by
    apply mul_right_cancel₀ z
    linear_combination h1 - A*h0
  have second : A^2*c=e*B^2 := by
    apply mul_right_cancel₀ z
    linear_combination h2 - A^2*h0
  have Bn : B≠0 := by
    intro b
    rw [b,mul_zero] at first
    have a := (mul_eq_zero.mp first).resolve_right d0
    rcases active with v|v
    · exact v a
    · exact v b
  exfalso
  apply price
  apply mul_right_cancel₀ (pow_ne_zero 2 Bn)
  calc
    d^2 * B^2 = (d*B)^2 := by ring
    _ = (A*c)^2 := by rw [first]
    _ = c*(A^2*c) := by ring
    _ = c*(e*B^2) := by rw [second]
    _ = (c*e)*B^2 := by ring

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem terminal (A B U V : ZMod 23) (active : A≠0 ∨ B≠0)
    (h0 : U=(12*13)*V) (h1 : A*U=(13*14)*(B*V))
    (h2 : A^2*U=(14*15)*(B^2*V)) : U=0 ∧ V=0 := by
  exact geometric (K := ZMod 23) A B U V (12*13) (13*14) (14*15) (by decide)
    (by decide) (by decide) active h0 h1 h2
end PEqualNP.Outside.QuadraticTail238
