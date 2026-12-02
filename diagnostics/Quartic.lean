import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_236.Quartic
open Polynomial Finset
open scoped BigOperators
noncomputable section
abbrev P := ℝ[X]
abbrev I := Fin 9

def zeros (e : I → ℝ) (s : Finset I) : P := ∏ i ∈ s, (X-C (e i))
theorem zerosBound (e : I → ℝ) (s : Finset I) : (zeros e s).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeros]
  | @insert a s ha ih =>
    rw [zeros, prod_insert ha, card_insert_of_notMem ha]
    have h := natDegree_mul_le (X-C (e a)) (zeros e s)
    have h1 : (X-C (e a)).natDegree = 1 := natDegree_X_sub_C _
    change ((X-C (e a)) * zeros e s).natDegree ≤ _
    omega

theorem zerosVal (e : I → ℝ) (s : Finset I) (x : ℝ) :
    (zeros e s).eval x = ∏ i ∈ s, (x-e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeros]
  | @insert a s ha ih =>
    simp only [zeros,prod_insert ha,eval_mul,eval_sub,eval_X,eval_C] at ih ⊢
    rw [ih]

theorem zerosHit (e : I → ℝ) (s : Finset I) (i : I) (hi : i ∈ s) :
    (zeros e s).eval (e i) = 0 := by
  rw [zerosVal]
  exact prod_eq_zero hi (sub_self _)

theorem zerosMiss (e : I → ℝ) (inj : Function.Injective e) (s : Finset I) (i : I)
    (hi : i ∉ s) : (zeros e s).eval (e i) ≠ 0 := by
  rw [zerosVal]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun z => hi (inj z ▸ hj))

def front : Finset I := {0,1,2,3,4}
def back : Finset I := {5,6,7,8}
theorem cardFront : front.card=5 := by decide
theorem cardBack : back.card=4 := by decide
theorem halves : ∀i:I, i ∈ front ∨ i ∈ back := by decide

private theorem sumBound (s : Finset I) (p : I → P) (n : ℕ)
    (h : ∀i ∈ s, (p i).natDegree ≤ n) : (∑i ∈ s,p i).natDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (natDegree_add_le _ _).trans (max_le (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi))))

def fit (e y : I → ℝ) : P :=
  ∑ i ∈ front,C (y i / (zeros e (front.erase i)).eval (e i)) * zeros e (front.erase i)

theorem fitBound (e y : I → ℝ) : (fit e y).natDegree ≤ 4 := by
  classical
  apply sumBound
  intro i hi
  have bound := zerosBound e (front.erase i)
  have size := card_erase_add_one hi
  have base := cardFront
  apply (natDegree_mul_le _ _).trans
  simp only [natDegree_C,zero_add]
  omega

theorem fitFront (e y : I → ℝ) (inj : Function.Injective e) (j : I) (hj : j ∈ front) :
    (fit e y).eval (e j) = y j := by
  classical
  simp only [fit,eval_finsetSum,eval_mul,eval_C]
  rw [sum_eq_single j]
  · have nz := zerosMiss e inj (front.erase j) j (notMem_erase j front)
    field_simp
  · intro i hi hne
    rw [zerosHit e (front.erase i) j (mem_erase.mpr ⟨Ne.symm hne,hj⟩),mul_zero]
  · exact fun h => (h hj).elim

/-- Nine distinct abscissae, an annihilator through degree seven, and four orthogonality
conditions force the blockwise data to interpolate by a quartic. -/
theorem interpolate (e w y : I → ℝ) (inj : Function.Injective e) (nonzero : ∀i,w i ≠ 0)
    (ann : ∀p : P,p.natDegree ≤ 7 → ∑i,w i * p.eval (e i) = 0)
    (orth : ∀p : P,p.natDegree ≤ 3 → ∑i,w i * y i * p.eval (e i) = 0) :
    ∃p : P,p.natDegree ≤ 4 ∧ ∀i,p.eval (e i) = y i := by
  classical
  let p := fit e y
  have deg : p.natDegree ≤ 4 := fitBound e y
  have frontEq (i : I) (hi : i ∈ front) : p.eval (e i)=y i := fitFront e y inj i hi
  refine ⟨p,deg,?_⟩
  intro j
  rcases halves j with frontJ | backJ
  · exact frontEq j frontJ
  let q := zeros e (back.erase j)
  have qdeg : q.natDegree ≤ 3 := by
    have h := zerosBound e (back.erase j)
    have c := card_erase_add_one backJ
    have b := cardBack
    omega
  have product := ann (p*q) ((natDegree_mul_le _ _).trans (by omega))
  have both := orth q qdeg
  have sumZero : (∑i,w i * (y i - p.eval (e i)) * q.eval (e i)) = 0 := by
    calc _ = (∑i,w i * y i * q.eval (e i)) - ∑i,w i * (p*q).eval (e i) := by
              rw [← sum_sub_distrib]
              apply sum_congr rfl
              intro i _
              rw [eval_mul]
              ring
         _ = 0 := by rw [product,both,sub_self]
  rw [sum_eq_single j] at sumZero
  · have nz : q.eval (e j) ≠ 0 := zerosMiss e inj _ j (notMem_erase j back)
    have v := (mul_eq_zero.mp sumZero).resolve_right nz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left (nonzero j))).symm
  · intro i _ ne
    rcases halves i with left | right
    · rw [frontEq i left,sub_self,mul_zero,zero_mul]
    · have hq : q.eval (e i)=0 := zerosHit e _ i (mem_erase.mpr ⟨ne,right⟩)
      rw [hq,mul_zero]
  · simp
end
end PEqualNP.Outside.L_gct_236.Quartic
