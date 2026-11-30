import PEqualNP.Outside.L_meta_10006
namespace RawProfile
open Finset PEqualNP.Outside.L_meta_10006
open scoped BigOperators

set_option maxRecDepth 8192 in
private theorem diagonal : ∀ p q : V, ∑ j, (zeroEntry matrix p j:ℤ)*code q j
    = if p=q then 25 else 0 := by
  intro p
  fin_cases p <;> decide +kernel

def hit {k : ℕ} (R : Fin k → Box) (p q : V) : ℕ :=
  ∑ j, if matrix q j then extra matrix R p j else 0

theorem hit_le {k : ℕ} (R : Fin k → Box) (p q : V) : hit R p q ≤ rowLoad matrix R p := by
  apply Finset.sum_le_sum
  intro j _
  split <;> omega

theorem own {k : ℕ} (R : Fin k → Box) (good : ∀ t, plain (R t)) (p : V) : hit R p p=0 := by
  apply Finset.sum_eq_zero
  intro j _
  cases h : matrix p j with
  | false => simp [h]
  | true =>
    have z : multiplicity R p j=0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨hp,hj⟩ := (Finset.mem_filter.mp ht).2
      have := good t p hp j hj
      simp_all
    simp [h,extra,z]

def left {k : ℕ} (R : Fin k → Box) (p : V) (t : Fin k) : ℤ := if p∈(R t).1 then 1 else 0
def right {k : ℕ} (R : Fin k → Box) (t : Fin k) (q : V) : ℤ :=
  ∑ j, if j∈(R t).2 then code q j else 0

theorem slots {k : ℕ} (R : Fin k → Box) (p q : V) :
    ∑ t, left R p t * right R t q = ∑ j, (multiplicity R p j:ℤ)*code q j := by
  unfold right
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [multiplicity,Finset.card_filter,Nat.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  by_cases a : p∈(R t).1 <;> by_cases b : j∈(R t).2 <;> simp [left,a,b]

theorem profile {k : ℕ} (R : Fin k → Box) (good : ∀ t, plain (R t))
    (covers : ∀ i j, matrix i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (p q : V) : ∑ t, left R p t*right R t q =
    (if p=q then 25 else 0)+(rowLoad matrix R p:ℤ)-5*(hit R p q:ℤ) := by
  rw [slots]
  simp_rw [multiplicity_eq matrix R good covers,Nat.cast_add,add_mul]
  rw [Finset.sum_add_distrib,diagonal]
  have ee : ∑ j, (extra matrix R p j:ℤ)*code q j =
      (rowLoad matrix R p:ℤ)-5*(hit R p q:ℤ) := by
    simp only [rowLoad,hit,Nat.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases h : matrix q j <;> simp [code,h] <;> ring
  rw [ee]
  ring
end RawProfile
