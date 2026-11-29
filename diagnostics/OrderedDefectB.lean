import Mathlib
namespace OrderedDefect
open Finset
open scoped BigOperators

variable {n : ℕ}

theorem propagate (a : Fin n → Fin n → ℚ) (d v : Fin n → ℚ) (s : ℚ)
    (h : ∀ i, 0 < d i) (nonneg : ∀ i j, 0 ≤ a i j)
    (back : ∀ i j, i ≤ j → a i j = 0) (hs : 0 ≤ s)
    (eqn : ∀ i, d i * v i = s + ∑ j, a i j*v j) :
    ∀ i, 0 ≤ v i := by
  suffices all : ∀ m : ℕ, ∀ hm : m<n, 0 ≤ v ⟨m,hm⟩ by
    intro i
    exact all i.val i.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    let i : Fin n := ⟨m,hm⟩
    have whole : 0 ≤ ∑ j, a i j * v j := by
      apply Finset.sum_nonneg
      intro j _
      by_cases lt : j<i
      · exact mul_nonneg (nonneg i j) (ih j.val lt j.isLt)
      · simp [back i j (le_of_not_gt lt)]
    exact nonneg_of_mul_nonneg_right (by rw [eqn]; linarith) (h i)

theorem noKernel (a : Fin n → Fin n → ℚ) (d v : Fin n → ℚ)
    (h : ∀ i, 0 < d i) (nonneg : ∀ i j, 0 ≤ a i j)
    (back : ∀ i j, i ≤ j → a i j = 0)
    (eqn : ∀ i, d i*v i = -(∑ j, v j) + ∑ j, a i j*v j) :
    v=0 := by
  have aligned (w : Fin n → ℚ) (hs : 0 ≤ -(∑ j, w j))
      (eqs : ∀ i, d i*w i = -(∑ j, w j) + ∑ j, a i j*w j) : w=0 := by
    have hn := propagate a d w _ h nonneg back hs eqs
    funext i
    have hi := Finset.single_le_sum (f := w) (fun j _ => hn j) (Finset.mem_univ i)
    change w i=0
    linarith [hn i]
  by_cases hs : 0 ≤ -(∑ j, v j)
  · exact aligned v hs eqn
  · have hv (i : Fin n) : d i*(-v i) = -(∑ j, -v j) + ∑ j, a i j*(-v j) := by
      simp only [mul_neg,Finset.sum_neg_distrib,neg_neg]
      linarith [eqn i]
    have he := aligned (fun j => -v j) (by simp; linarith) hv
    funext i
    have hh := congrFun he i
    simpa using hh

/-- Directed cross-incidences ordered toward earlier flags preserve full rank
after including every selected positive surplus. -/
theorem rank (a : Fin n → Fin n → ℚ) (d : Fin n → ℚ)
    (h : ∀ i, 0 < d i) (nonneg : ∀ i j, 0 ≤ a i j)
    (back : ∀ i j, i ≤ j → a i j=0) :
    (Matrix.of (fun i j : Fin n => (if i=j then d i else 0) + 1 - a i j)).rank = n := by
  let B : Matrix (Fin n) (Fin n) ℚ :=
    Matrix.of (fun i j => (if i=j then d i else 0) + 1 - a i j)
  have ker : LinearMap.ker B.mulVecLin=⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    apply noKernel a d v h nonneg back
    intro i
    have hh := congrFun (show B.mulVecLin v=0 from hv) i
    change (∑ j, ((if i=j then d i else 0) + 1 - a i j)*v j) = 0 at hh
    simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] at hh
    linarith
  have eq := B.mulVecLin.finrank_range_add_finrank_ker
  rw [ker] at eq
  change B.rank=n
  simpa [Matrix.rank,Module.finrank_pi] using eq
end OrderedDefect
