import Mathlib

namespace LegalUpdate
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A nonnegative perturbation supported on a constant positive rectangle
of the inverse cannot destroy invertibility. -/
theorem trivial (U N X : Matrix V V ℚ) (left : U*N=1)
    (P Q : Finset V) (blank : ∀ p ∈ P, ∀ l ∈ Q, U l p = 1/25)
    (pos : ∀ p l, 0 ≤ X p l)
    (row : ∀ p, p ∉ P → ∀ l, X p l = 0)
    (col : ∀ l, l ∉ Q → ∀ p, X p l = 0)
    (v : V → ℚ) (hz : (N+X).mulVecLin v = 0) : v=0 := by
  classical
  let y := X.mulVecLin v
  have hx : N.mulVecLin v + y = 0 := by simpa [y] using hz
  have ident : U.mulVecLin (N.mulVecLin v) = v := by
    have hl := congrArg (fun M : Matrix V V ℚ => M.mulVecLin v) left
    simpa only [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one,
      LinearMap.id_apply] using hl
  have rel := congrArg (fun z => U.mulVecLin z) hx
  simp only [map_add, map_zero, ident] at rel
  have outside (p : V) (hp : p ∉ P) : y p = 0 := by
    change ∑ l, X p l*v l = 0
    simp [row p hp]
  let c := -(1/25 : ℚ) * ∑ p, y p
  have const (l : V) (hl : l ∈ Q) : v l = c := by
    have eq := congrFun rel l
    change v l + (∑ p, U l p*y p) = 0 at eq
    have inner : (∑ p, U l p*y p) = (1/25 : ℚ)*∑ p, y p := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p ∈ P
      · rw [blank p h l hl]
      · simp [outside p h]
    rw [inner] at eq
    dsimp [c]
    linarith
  have yy (p : V) : y p = (∑ l, X p l)*c := by
    change (∑ l, X p l*v l) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l ∈ Q
    · rw [const l hl]
    · simp [col l hl]
  have sy : (∑ p, y p) = (∑ p, ∑ l, X p l)*c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun p _ => yy p)
  have sc : c = -(1/25 : ℚ)*(∑ p, ∑ l, X p l)*c := by
    calc c = -(1/25 : ℚ)*∑ p, y p := rfl
         _ = _ := by rw [sy]; ring
  have ht : 0 ≤ ∑ p, ∑ l, X p l :=
    Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun l _ => pos p l))
  have factor : ((1:ℚ) + (∑ p, ∑ l, X p l)/25)*c = 0 := by nlinarith only [sc]
  have hc : c = 0 := (mul_eq_zero.mp factor).resolve_left (by linarith)
  have hy : y = 0 := by funext p; simp [yy p,hc]
  simpa [hy] using rel

theorem full (U N X : Matrix V V ℚ) (left : U*N=1)
    (P Q : Finset V) (blank : ∀ p ∈ P, ∀ l ∈ Q, U l p = 1/25)
    (pos : ∀ p l, 0 ≤ X p l)
    (row : ∀ p, p ∉ P → ∀ l, X p l = 0)
    (col : ∀ l, l ∉ Q → ∀ p, X p l = 0) :
    (N+X).rank = Fintype.card V := by
  have ker : LinearMap.ker (N+X).mulVecLin = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    exact trivial U N X left P Q blank pos row col x hx
  have h := (N+X).mulVecLin.finrank_range_add_finrank_ker
  rw [ker] at h
  simpa [Matrix.rank,Module.finrank_pi] using h
end LegalUpdate
