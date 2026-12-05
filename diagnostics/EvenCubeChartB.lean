import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_237.EvenCubeChart

/-- Coefficients of the third power of C+D*cosh in modes 0,1,2,3. -/
noncomputable def q0 (c d : ℝ) := c^3+3*c*d^2/2
noncomputable def q1 (c d : ℝ) := 3*c^2*d+3*d^3/4
noncomputable def q2 (c d : ℝ) := 3*c*d^2/2
noncomputable def q3 (d : ℝ) := d^3/4

theorem identities (c d : ℝ) :
    (q2 c d)^2=3*(q1 c d-3*q3 d)*q3 d ∧
    (q2 c d)^3=54*(q3 d)^2*(q0 c d-q2 c d) := by
  constructor <;> simp only [q0,q1,q2,q3] <;> ring

noncomputable def ann (w t : ℝ) : ℝ := t*(t-w)*(t-4*w)*(t-9*w)

theorem filter (w t : ℝ) :
    ann w t=t^4-14*w*t^3+49*w^2*t^2-36*w^3*t := by unfold ann; ring

/-- Eight equal even-moment rows imply the four cubic annihilator rows, including all collisions. -/
theorem rows {ι : Type} (s : Finset ι) (mass mode : ι → ℝ)
    (w z0 z1 z2 z3 : ℝ)
    (jet : ∀ k : ℕ, k≤7 → (∑ i ∈ s, mass i*(mode i)^k) =
        z0*(0:ℝ)^k+z1*w^k+z2*(4*w)^k+z3*(9*w)^k)
    (j : ℕ) (hj : j≤3) : (∑ i ∈ s, mass i*(mode i)^j*ann w (mode i))=0 := by
  have point (i : ι) :
      mass i*(mode i)^j*ann w (mode i) =
      mass i*(mode i)^(j+4)-14*w*(mass i*(mode i)^(j+3))+
      49*w^2*(mass i*(mode i)^(j+2))-36*w^3*(mass i*(mode i)^(j+1)) := by
    rw [filter]
    simp only [pow_add]
    ring
  simp only [point,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [jet (j+4) (by omega),jet (j+3) (by omega),jet (j+2) (by omega),jet (j+1) (by omega)]
  simp only [pow_add]
  ring

end PEqualNP.Outside.L_gct_237.EvenCubeChart
