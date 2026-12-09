import Mathlib
namespace MatchingRectangleFloor.Harmonic
open Finset

theorem cs {I : Type} (T : Finset I) (f : I → ℚ) :
    (∑ i∈T,f i)^2 ≤ (T.card : ℚ)*∑ i∈T,f i^2 := by
  classical
  by_cases empty : T=∅
  · simp [empty]
  let s := ∑ i∈T,f i
  let n := (T.card : ℚ)
  have hn : 0 < n := by dsimp [n];exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have zero : 0 ≤ ∑ i∈T,(n*f i-s)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have form (i) : (n*f i-s)^2=n^2*(f i)^2-(2*n*s)*f i+s^2 := by ring
  simp only [form,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at zero
  change 0 ≤ n^2*(∑ i∈T,f i^2)-(2*n*s)*s+n*s^2 at zero
  change s^2 ≤ n*_
  apply (mul_le_mul_iff_right₀ hn).mp
  nlinarith only [zero]

theorem project {I : Type} [Fintype I] [DecidableEq I] (P : I → I → ℚ)
    (symmetric : ∀ i j,P i j=P j i)
    (square : ∀ i j,(∑ k,P i k*P k j)=P i j)
    (T : Finset I) : (∑ i∈T,∑ j∈T,P i j) ≤ T.card := by
  let v := fun i => ∑ j∈T,P i j
  have cross (i j) : (∑ k,P k i*P k j)=P i j := by
    simpa only [symmetric _ i] using square i j
  have vv : (∑ i, v i^2)=∑ i∈T,v i := by
    simp only [v,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    simp only [cross]
  let e := fun i => if i∈T then (1:ℚ) else 0
  have rem : 0 ≤ ∑ i,(e i-v i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have ex (i : I) : (e i-v i)^2=e i^2-2*(e i*v i)+v i^2 := by ring
  have hx (i : I) : e i^2=e i := by by_cases hi : i∈T <;> simp [e,hi]
  simp only [ex,sum_add_distrib,sum_sub_distrib,←mul_sum,hx,vv] at rem
  have ee : (∑ i,e i)=(T.card : ℚ) := by simp [e]
  have ev : (∑ i,e i*v i)=∑ i∈T,v i := by simp [e,ite_mul]
  rw [ee,ev] at rem
  change (∑ i∈T,v i) ≤ T.card
  linarith

theorem rectangle {I R : Type} [Fintype I] [DecidableEq I] [Fintype R]
    (P : I → I → ℚ) (g : R → I → ℚ) (d : ℚ) (dn : 0 ≤ d)
    (symmetric : ∀ i j,P i j=P j i)
    (square : ∀ i j,(∑ k,P i k*P k j)=P i j)
    (mom : ∀ i j,d*(∑ r,g r i*g r j)=(Fintype.card R : ℚ)*P i j)
    (U : Finset R) (T : Finset I) :
    d*(∑ r∈U,∑ i∈T,g r i)^2 ≤ (Fintype.card R : ℚ)*U.card*T.card := by
  classical
  let f := fun r => ∑ i∈T,g r i
  have total : d*(∑ r,f r^2)=(Fintype.card R : ℚ)*(∑ i∈T,∑ j∈T,P i j) := by
    simp only [f,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [mul_sum,mom]
  have all : (∑ r∈U,f r^2) ≤ ∑ r,f r^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ U) (fun _ _ _ => sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left (cs U f) dn
  have h₂ := mul_le_mul_of_nonneg_left all (by positivity : 0 ≤ d*(U.card : ℚ))
  have h₃ := mul_le_mul_of_nonneg_left (project P symmetric square T) (by positivity : 0 ≤ (Fintype.card R : ℚ))
  have h₄ := mul_le_mul_of_nonneg_left (total.le.trans h₃) (by positivity : 0 ≤ (U.card : ℚ))
  change d*(∑ r∈U,f r)^2 ≤ _
  nlinarith only [h₁,h₂,h₄]

end MatchingRectangleFloor.Harmonic
