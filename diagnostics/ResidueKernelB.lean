import Mathlib

namespace ResidueKernel
open Finset LinearMap Module
open scoped BigOperators
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V]
variable (U N X : Matrix V V F) (left : U*N=1)
  (P Q : Finset V) (a : F) (blank : ∀ p ∈ P, ∀ l ∈ Q, U l p = a)
  (row : ∀ p, p ∉ P → ∀ l, X p l = 0)
  (col : ∀ l, l ∉ Q → ∀ p, X p l = 0)

def totalMap (X : Matrix V V F) : (V → F) →ₗ[F] F where
  toFun v := ∑ p, (X.mulVecLin v) p
  map_add' x y := by
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum,smul_eq_mul]

include left blank row col in
theorem equation (v : V → F) (hz : (N+X).mulVecLin v=0) :
    (1 + a*(∑ p, ∑ l, X p l)) * totalMap X v = 0 ∧
    (totalMap X v=0 → v=0) := by
  classical
  let y := X.mulVecLin v
  have s : N.mulVecLin v + y = 0 := by simpa [y] using hz
  have ident : U.mulVecLin (N.mulVecLin v) = v := by
    have h := congrArg (fun M : Matrix V V F => M.mulVecLin v) left
    simpa only [Matrix.mulVecLin_mul, comp_apply, Matrix.mulVecLin_one,id_apply] using h
  have rel := congrArg (fun w => U.mulVecLin w) s
  simp only [map_add,map_zero,ident] at rel
  have outside (p : V) (hp : p ∉ P) : y p=0 := by
    change ∑ l, X p l*v l=0
    simp [row p hp]
  have fixed (l : V) (hl : l ∈ Q) : v l = -a * totalMap X v := by
    have e := congrFun rel l
    change v l + (∑ p, U l p*y p) = 0 at e
    have h : (∑ p, U l p*y p) = a*(∑ p,y p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p ∈ P
      · rw [blank p hp l hl]
      · simp [outside p hp]
    rw [h] at e
    change v l = -a * (∑ p,y p)
    linear_combination e
  have yy (p : V) : y p = (∑ l,X p l)*(-a*totalMap X v) := by
    change (∑ l,X p l*v l)=_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l∈Q
    · rw [fixed l hl]
    · simp [col l hl]
  have sy : totalMap X v = (∑ p, ∑ l,X p l)*(-a*totalMap X v) := by
    change (∑ p,y p)=_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun p _ => yy p)
  constructor
  · linear_combination sy
  · intro h
    have zero : y=0 := by funext p; simp [yy p,h]
    simpa [zero] using rel

include left blank row col in
theorem lower : Fintype.card V ≤ (N+X).rank+1 := by
  let T := ker (N+X).mulVecLin
  let g : T →ₗ[F] F := (totalMap X).comp T.subtype
  have ker0 : ker g=⊥ := by
    apply le_antisymm _ bot_le
    intro v h
    exact Subtype.ext ((equation U N X left P Q a blank row col v.val v.property).2 h)
  have dim := g.finrank_range_add_finrank_ker
  rw [ker0] at dim
  have le := Submodule.finrank_mono (show LinearMap.range g ≤ (⊤ : Submodule F F) from le_top)
  have kt : finrank F T ≤ 1 := by
    have e : finrank F (LinearMap.range g) = finrank F T := by simpa using dim
    rw [←e]
    simpa using le
  have z := (N+X).mulVecLin.finrank_range_add_finrank_ker
  change (N+X).rank + finrank F T = finrank F (V → F) at z
  rw [Module.finrank_pi] at z
  omega

include left blank row col in
theorem full (good : 1+a*(∑ p, ∑ l, X p l) ≠ 0) : (N+X).rank=Fintype.card V := by
  have ker0 : ker (N+X).mulVecLin=⊥ := by
    apply le_antisymm _ bot_le
    intro v h
    have z := equation U N X left P Q a blank row col v h
    exact z.2 ((mul_eq_zero.mp z.1).resolve_left good)
  have z := (N+X).mulVecLin.finrank_range_add_finrank_ker
  rw [ker0] at z
  simpa [Matrix.rank,Module.finrank_pi] using z
end ResidueKernel
