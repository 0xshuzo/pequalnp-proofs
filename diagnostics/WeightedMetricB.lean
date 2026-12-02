import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10008.WeightedMetric
open scoped BigOperators
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] [DecidableEq ι] [DecidableEq J]

def dot (x y : ι → ℝ) : ℝ := ∑ i,x i * y i
def combine (w : J → ι → ℝ) (x : J → ℝ) (i : ι) : ℝ := ∑ j, x j * w j i

theorem dot_sum_left (x : J → ℝ) (w : J → ι → ℝ) (y : ι → ℝ) :
    dot (combine w x) y = ∑ j, x j * dot (w j) y := by
  classical
  unfold dot combine
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem inner_gram (w : J → ι → ℝ) (U V : ℝ)
    (gram : ∀ i j, dot (w i) (w j) = (if i=j then U else 0)+V)
    (x : J → ℝ) :
    dot (combine w x) (combine w x) = U * (∑ j, (x j)^2) + V * (∑ j,x j)^2 := by
  have swap (a b : ι → ℝ) : dot a b = dot b a := by
    unfold dot; simp [mul_comm]
  rw [dot_sum_left]
  have each (j : J) : dot (w j) (combine w x) = U*x j + V*(∑ i,x i) := by
    rw [swap, dot_sum_left]
    simp_rw [gram, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    rw [← Finset.sum_mul]
    simp [mul_comm]
  simp_rw [each, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, Finset.mul_sum]
  have z : (∑ j, x j * (U*x j)) = ∑ j, U*(x j)^2 := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [z]
  simp_rw [← Finset.mul_sum]
  ring

/-- B is the Gram eigenvalue on the bank of e exceptional columns. -/
theorem signed_coordinates (U V e c S T a alpha beta : ℝ)
    (B : ℝ) (hB : B=U+e*V) (pos : B≠0) :
    10*S + (alpha-1)*(V*S/B)*(10*e-a*c)+10*beta*T =
      S*(10*U+a*V*c)/B + alpha*(V*S/B)*(10*e-a*c)+10*beta*T := by
  field_simp [pos]
  rw [hB]
  ring

theorem signed_norm (U V e S T Q R alpha beta B : ℝ)
    (hB : B=U+e*V) (pos : B≠0) :
    U*(Q + e*((alpha-1)*V*S/B)^2 + 2*((alpha-1)*V*S/B)*beta*T + beta^2*R) +
      V*(S+e*(alpha-1)*V*S/B+beta*T)^2 =
    U*Q + U*V*S^2/B + alpha^2*e*V^2*S^2/B + 2*alpha*beta*V*S*T +
      beta^2*(U*R+V*T^2) := by
  field_simp [pos]
  rw [hB]
  ring
end PEqualNP.Outside.L_meta_10008.WeightedMetric
