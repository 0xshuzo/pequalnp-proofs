import Mathlib

namespace MatchingRectangleFloor.Covariance
open Finset

def avg {I : Type} [Fintype I] (w a : I → ℚ) : ℚ := ∑ x, w x*a x

/-- The covariance argument is an identity of ordinary finite rational sums. -/
theorem one_rectangle {I : Type} [Fintype I] (w p₀ p₁ q₀ q₁ : I → ℚ)
    (wpos : ∀ i, 0 ≤ w i) (pnonneg : ∀ i, 0 ≤ p₀ i ∧ 0 ≤ p₁ i)
    (qnonneg : ∀ i, 0 ≤ q₀ i ∧ 0 ≤ q₁ i) (a b delta : ℚ)
    (same : avg w (fun i => p₀ i*q₀ i)=a)
    (rowmix : avg w (fun i => p₁ i*q₀ i)=a)
    (colmix : avg w (fun i => p₀ i*q₁ i)=a)
    (diagonal : avg w (fun i => p₁ i*q₁ i)=b)
    (row : avg w (fun i => max (p₁ i-p₀ i) 0*q₀ i) ≤ a/5+delta)
    (col : avg w (fun i => p₀ i*max (q₁ i-q₀ i) 0) ≤ a/5+delta) : a-b ≤ 2*a/5+2*delta := by
  have at_i (i : I) : -(p₁ i-p₀ i)*(q₁ i-q₀ i) ≤
      max (p₁ i-p₀ i) 0*q₀ i + p₀ i*max (q₁ i-q₀ i) 0 := by
    obtain ⟨px,py⟩ := pnonneg i
    obtain ⟨qx,qy⟩ := qnonneg i
    have pq : 0 ≤ (p₁ i-p₀ i)*(q₁ i-q₀ i) ∨ (p₁ i ≤ p₀ i ∧ q₀ i ≤ q₁ i) ∨
        (p₀ i ≤ p₁ i ∧ q₁ i ≤ q₀ i) := by
      rcases le_total (p₁ i) (p₀ i) with h|h <;> rcases le_total (q₁ i) (q₀ i) with k|k
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      · exact Or.inr (Or.inl ⟨h,k⟩)
      · exact Or.inr (Or.inr ⟨h,k⟩)
      · exact Or.inl (mul_nonneg (by linarith) (by linarith))
    rcases pq with h|⟨h,k⟩|⟨h,k⟩
    · have hp : 0 ≤ max (p₁ i-p₀ i) 0*q₀ i := mul_nonneg (le_max_right _ _) qx
      have hq : 0 ≤ p₀ i*max (q₁ i-q₀ i) 0 := mul_nonneg px (le_max_right _ _)
      nlinarith
    · rw [max_eq_right (by linarith : p₁ i-p₀ i ≤ 0), max_eq_left (by linarith : 0 ≤ q₁ i-q₀ i)]
      nlinarith [mul_nonneg py (sub_nonneg.mpr k)]
    · rw [max_eq_left (by linarith : 0 ≤ p₁ i-p₀ i), max_eq_right (by linarith : q₁ i-q₀ i ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) qy]
  have main := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (at_i i) (wpos i))
  have eq : (∑ i, w i * (-(p₁ i-p₀ i)*(q₁ i-q₀ i))) = a-b := by
    calc
      _ = ∑ i, ((w i*(p₁ i*q₀ i)+w i*(p₀ i*q₁ i))-w i*(p₀ i*q₀ i)-w i*(p₁ i*q₁ i)) := by
        apply sum_congr rfl; intro i _; ring
      _ = _ := by
        simp only [sum_sub_distrib,sum_add_distrib]
        unfold avg at same rowmix colmix diagonal
        linarith
  rw [eq] at main
  simp only [mul_add,sum_add_distrib] at main
  unfold avg at row col
  linarith

/-- Sum the disjoint-rectangle estimates, with no dependence on any
protocol-tree representation. r is the number of accepting rectangles. -/
theorem combine (r l h : ℕ) (u v : Fin r → ℚ)
    (disjoint : ∑ i, u i=1) (single : ∑ i, v i ≤ (1/2:ℚ))
    (loss : ∀ i, u i-v i ≤ 2*u i/5 + 2*(9*(2*(l:ℚ)+1)/(2:ℚ)^h)) :
    2^h ≤ 180*r*(2*l+1) := by
  have k := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => loss i)
  simp only [sum_sub_distrib,sum_add_distrib,disjoint,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at k
  rw [← sum_div, ← mul_sum, disjoint] at k
  have positive : (0:ℚ)<2^h := by positivity
  have hmass : (1/10:ℚ) ≤ (r:ℚ)*(18*(2*(l:ℚ)+1))/(2:ℚ)^h := by
    ring_nf at k ⊢
    linarith
  have q := (le_div_iff₀ positive).mp hmass
  have goal : (2:ℚ)^h ≤ 180*(r:ℚ)*(2*(l:ℚ)+1) := by linarith
  exact_mod_cast goal

end MatchingRectangleFloor.Covariance
