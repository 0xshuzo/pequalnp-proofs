import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_10008.EightDemand
open Finset
open scoped BigOperators

theorem eight_neighbors {V : Type} [Fintype V] (d : V → ℕ) (contact : V → V → ℤ)
    (nonneg : ∀ x y, 0 ≤ contact x y)
    (sym : ∀ x y, contact x y = contact y x)
    (row : ∀ x, ∑ y, contact x y = 2*(d x : ℤ))
    (total : 3*(Fintype.card V : ℤ) < ∑ x, (d x : ℤ)) :
    ∃ x, 4 ≤ d x ∧ 8 ≤ ∑ y, (if 2 ≤ d y then contact x y else 0) := by
  classical
  by_contra! weak
  let shared (x y : V) : ℤ := if 4 ≤ d x ∧ d y < 2 then contact x y else 0
  let price (x : V) : ℤ := if 4 ≤ d x then 2*(d x : ℤ)-7 else 0
  let cap (x : V) : ℤ := if d x < 2 then 2*(d x : ℤ) else 0
  have below (x : V) : price x ≤ ∑ y, shared x y := by
    by_cases h : 4 ≤ d x
    · have eq : (∑ y, shared x y) + (∑ y, if 2 ≤ d y then contact x y else 0) = 2*(d x : ℤ) := by
        rw [←sum_add_distrib, ←row]
        apply sum_congr rfl
        intro y _
        by_cases hy : 2 ≤ d y
        · simp [shared,h,hy,Nat.not_lt.mpr hy]
        · simp [shared,h,hy,Nat.lt_of_not_ge hy]
      have lim := weak x h
      simp only [price, if_pos h]
      omega
    · simp [price,shared,h]
  have above (y : V) : (∑ x, shared x y) ≤ cap y := by
    by_cases hy : d y < 2
    · calc
        _ ≤ ∑ x, contact y x := by
          apply sum_le_sum
          intro x _
          by_cases hx : 4 ≤ d x
          · simp [shared,hx,hy,sym x y]
          · simpa [shared,hx] using nonneg y x
        _ = _ := by rw [row]; simp [cap,hy]
    · simp [shared,hy,cap]
  have sumle : (∑ x, price x) ≤ ∑ y, cap y := by
    calc
      _ ≤ ∑ x, ∑ y, shared x y := sum_le_sum (fun x _ => below x)
      _ = ∑ y, ∑ x, shared x y := sum_comm
      _ ≤ _ := sum_le_sum (fun y _ => above y)
  have localPrice (x : V) : (d x : ℤ)-3 ≤ price x - cap x := by
    dsimp [price,cap]
    split <;> split <;> omega
  have all := sum_le_sum (s := (univ : Finset V)) (fun x _ => localPrice x)
  simp only [sum_sub_distrib, ←mul_sum, sum_const, card_univ, nsmul_eq_mul] at all
  omega
end PEqualNP.Outside.L_meta_10008.EightDemand
