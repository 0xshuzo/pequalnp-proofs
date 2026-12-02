import PEqualNP.Defs

open Polynomial

namespace RationalPressure239

/-- The order of a real root costs its multiplicity times its algebraic degree. -/
theorem degree_pressure (q : ℚ[X]) (hq : q ≠ 0) (x : ℝ) (hx : IsIntegral ℚ x) :
    (minpoly ℚ x).natDegree *
      (q.map (algebraMap ℚ ℝ)).rootMultiplicity x ≤ q.natDegree := by
  let d := minpoly ℚ x
  have hd : d ≠ 0 := minpoly.ne_zero hx
  have hdR : d.map (algebraMap ℚ ℝ) ≠ 0 := by
    exact Polynomial.map_ne_zero hd
  have hi : Irreducible d := minpoly.irreducible hx
  have hs : d.Separable := by
    first | exact hi.separable | exact?
  have simple : (d.map (algebraMap ℚ ℝ)).rootMultiplicity x = 1 := by
    have hu := Polynomial.rootMultiplicity_le_one_of_separable
      (hs.map (f := algebraMap ℚ ℝ)) x
    have hz : (d.map (algebraMap ℚ ℝ)).IsRoot x := by
      change (d.map (algebraMap ℚ ℝ)).eval x = 0
      simpa only [Polynomial.eval_map, Polynomial.aeval_def] using minpoly.aeval ℚ x
    have hp := (Polynomial.rootMultiplicity_pos hdR).2 hz
    omega
  suffices H : ∀ (n : ℕ) (f : ℚ[X]), f.natDegree = n → f ≠ 0 →
      d.natDegree * (f.map (algebraMap ℚ ℝ)).rootMultiplicity x ≤ f.natDegree by
    exact H _ q rfl hq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f deg hf
    have hfR : f.map (algebraMap ℚ ℝ) ≠ 0 := Polynomial.map_ne_zero hf
    by_cases zero : (f.map (algebraMap ℚ ℝ)).IsRoot x
    · have value : aeval x f = 0 := by
        change (f.map (algebraMap ℚ ℝ)).eval x = 0 at zero
        simpa only [Polynomial.aeval_def, ← Polynomial.eval_map] using zero
      obtain ⟨g, hg⟩ := minpoly.dvd ℚ x value
      have gne : g ≠ 0 := by intro z; simp [hg,z] at hf
      have gR : g.map (algebraMap ℚ ℝ) ≠ 0 := Polynomial.map_ne_zero gne
      have degprod : f.natDegree = d.natDegree + g.natDegree := by
        rw [hg, Polynomial.natDegree_mul hd gne]
      have pos : 0 < d.natDegree := minpoly.natDegree_pos hx
      have step := ih g.natDegree (by omega) g rfl gne
      rw [hg, Polynomial.map_mul, Polynomial.rootMultiplicity_mul (mul_ne_zero hdR gR),
        simple, Nat.mul_add, Nat.mul_one, Polynomial.natDegree_mul hd gne]
      omega
    · have hz : (f.map (algebraMap ℚ ℝ)).rootMultiplicity x = 0 := by
        by_contra contra
        exact zero ((Polynomial.rootMultiplicity_pos hfR).1 (Nat.pos_of_ne_zero contra))
      simp [hz]

end RationalPressure239
