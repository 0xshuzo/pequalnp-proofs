import Mathlib

namespace AndreevFloor

/-- Both sides of the physical 2n-bit split have exactly n coordinates. -/
theorem balanced_layout_exists {n m : ℕ} (hm : 0 < m) (eqN : n = 2^m) :
    ∃ width : Fin m → ℕ,
      (∀ i, width i = n/m ∨ width i = n/m+1) ∧
      Nonempty (Fin n ≃ (i : Fin m) × Fin (width i)) ∧
      Nonempty (Fin (2*n) ≃ (Fin m → Bool) ⊕ Fin n) := by
  classical
  let r := n%m
  have hr : r < m := Nat.mod_lt n hm
  let U : Finset (Fin m) := Finset.filter (fun i : Fin m => i.val < r) Finset.univ
  let e : {i : Fin m // i ∈ U} ≃ Fin r := {
    toFun := fun i => ⟨i.1.1,(Finset.mem_filter.mp i.property).2⟩
    invFun := fun j => ⟨⟨j.val,j.isLt.trans hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have card : U.card = r := by simpa using Fintype.card_congr e
  let width (i : Fin m) := n/m + if i ∈ U then 1 else 0
  have total : ∑ i, width i = n := by
    calc
      _ = m*(n/m)+U.card := by simp [width,Finset.sum_add_distrib]
      _ = n := by rw [card,Nat.add_comm]; exact Nat.mod_add_div n m
  refine ⟨width,?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ U <;> simp [width,h]
  · apply Fintype.card_eq.mp
    simpa only [Fintype.card_fin,Fintype.card_sigma] using total.symm
  · apply Fintype.card_eq.mp
    simp [Fintype.card_fun,eqN,two_mul]

/-- Every block of floor or ceiling width meets the probability calculation's lower bound. -/
theorem width_lower {n m : ℕ} (hm : 0 < m) (hn : m ≤ n) (w : ℕ)
    (wide : n/m ≤ w) : n ≤ 2*m*w := by
  have one : 1 ≤ n/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hn)
  have cut : n < (n/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have top : (n/m+1)*m ≤ (2*w)*m := Nat.mul_le_mul_right m (by omega)
  nlinarith only [cut,top]

end AndreevFloor
