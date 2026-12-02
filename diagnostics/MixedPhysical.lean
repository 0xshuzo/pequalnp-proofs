import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_239.MixedPhysical

open Polynomial

abbrev Poly := ℝ[X]

/-- At a unit b, high contact of a mixed cubic forces the exact contact of
the two smooth cubands, before any choice of supports or coordinates. -/
theorem difference_order (a b c : Poly) (x : ℝ) (au : a ≠ 0) (bu : b.eval x ≠ 0)
    (fn : b^3-c^3+a^3 ≠ 0)
    (h : 3 * a.rootMultiplicity x < (b^3-c^3+a^3).rootMultiplicity x) :
    b ≠ c ∧ (b-c).rootMultiplicity x = 3 * a.rootMultiplicity x := by
  let Z : Poly := X-C x
  let n := 3 * a.rootMultiplicity x
  have ac : a^3 ≠ 0 := pow_ne_zero _ au
  have am : (a^3).rootMultiplicity x = n := by
    rw [show a^3=a*a*a by ring,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero au au) au),
      rootMultiplicity_mul (mul_ne_zero au au)]
    dsimp [n]; omega
  have lo : Z^n ∣ a^3 := (le_rootMultiplicity_iff ac).1 (by rw [am])
  have hi : ¬ Z^(n+1) ∣ a^3 := by
    intro hz
    have := (le_rootMultiplicity_iff ac).2 hz
    omega
  have out1 : Z^(n+1) ∣ b^3-c^3+a^3 := (le_rootMultiplicity_iff fn).1 h
  have out0 : Z^n ∣ b^3-c^3+a^3 := dvd_trans (pow_dvd_pow Z (Nat.le_succ n)) out1
  have low : Z^n ∣ b^3-c^3 := by
    simpa only [add_sub_cancel_right] using dvd_sub out0 lo
  have high : ¬ Z^(n+1) ∣ b^3-c^3 := by
    intro hh
    apply hi
    have k := dvd_sub out1 hh
    rwa [add_sub_cancel_left] at k
  have dn : b ≠ c := by
    intro ee
    apply high
    simp [ee]
  refine ⟨dn,?_⟩
  let Q : Poly := b^2 + b*c + c^2
  have value : Q.eval x ≠ 0 := by
    simp only [Q, eval_add, eval_pow, eval_mul]
    nlinarith [sq_pos_of_ne_zero bu,sq_nonneg (b.eval x+2*c.eval x)]
  have qn : Q ≠ 0 := fun eq => value (by simp [eq])
  have prod : b^3-c^3 = (b-c)*Q := by dsimp [Q]; ring
  have nz : b^3-c^3 ≠ 0 := by rw [prod]; exact mul_ne_zero (sub_ne_zero.mpr dn) qn
  have l := (le_rootMultiplicity_iff nz).2 low
  have u : ¬ (n+1 ≤ (b^3-c^3).rootMultiplicity x) := fun h' => high ((le_rootMultiplicity_iff nz).1 h')
  have m : (b^3-c^3).rootMultiplicity x=n := by omega
  rwa [prod,rootMultiplicity_mul (mul_ne_zero (sub_ne_zero.mpr dn) qn),
    rootMultiplicity_eq_zero value,Nat.add_zero] at m

end PEqualNP.Outside.L_gct_239.MixedPhysical
