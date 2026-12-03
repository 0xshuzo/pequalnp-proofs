import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_238_Composition

open Polynomial

theorem scaleAtOne (p : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    (p.comp (C x * X)).rootMultiplicity 1 = p.rootMultiplicity x := by
  simpa using rootMultiplicity_comp_C_mul_X_add_C p x 0 1 (isUnit_iff_ne_zero.mpr hx.ne')

theorem cubeAt (p : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    (p.comp (X ^ 3)).rootMultiplicity x = p.rootMultiplicity (x ^ 3) := by
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨q, hf, hq⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp (x ^ 3)
  let n := p.rootMultiplicity (x ^ 3)
  let a : ℝ[X] := X ^ 2 + C x * X + (C x) ^ 2
  let u : ℝ[X] := a ^ n * q.comp (X ^ 3)
  have hqv : q.eval (x ^ 3) ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have hav : a.eval x ≠ 0 := by
    simp only [a, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    positivity
  have huv : u.eval x ≠ 0 := by
    simpa [u, eval_comp] using mul_ne_zero (pow_ne_zero n hav) hqv
  have hu : u ≠ 0 := fun h => huv (by simp [h])
  have hfactor : (X : ℝ[X]) ^ 3 - C (x ^ 3) = (X - C x) * a := by
    simp only [a, map_pow]
    ring
  have he : p.comp (X ^ 3) = u * (X - C x) ^ n := by
    calc
      p.comp (X ^ 3) = (((X - C (x ^ 3)) ^ n) * q).comp (X ^ 3) :=
        congrArg (fun t : ℝ[X] => t.comp (X ^ 3)) hf
      _ = u * (X - C x) ^ n := by
        simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, hfactor, mul_pow, u]
        ring
  rw [he, rootMultiplicity_mul_X_sub_C_pow hu, rootMultiplicity_eq_zero huv, zero_add]

end PEqualNP.Outside.L_gct_238_Composition
