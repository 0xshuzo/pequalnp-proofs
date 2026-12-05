
import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24455 : (
  ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop)
      (c : Fin n → ZMod 3), (∀ x y, Adj x y → c x ≠ c y) →
      ∀ (a : Fin n → ZMod 3 → ℤ) (b : ℤ),
      (∀ c' : Fin n → ZMod 3, (∀ x y, Adj x y → c' x ≠ c' y) → ∑ v, a v (c' v) ≤ b) →
      ∑ v, ∑ k, a v k ≤ 3 * b
  ) := by
  intro n Adj c hc a b hb
  have hshift : ∀ j : ZMod 3, ∑ v, a v (c v + j) ≤ b := by
    intro j
    apply hb (fun v => c v + j)
    intro x y hxy h
    exact hc x y hxy (add_right_cancel h)
  have hperm : ∀ v, ∑ k, a v k = ∑ j : ZMod 3, a v (c v + j) := by
    intro v
    exact (Fintype.sum_equiv (Equiv.addLeft (c v)) _ _ (fun j => rfl)).symm
  calc ∑ v, ∑ k, a v k = ∑ v, ∑ j : ZMod 3, a v (c v + j) := Finset.sum_congr rfl (fun v _ => hperm v)
    _ = ∑ j : ZMod 3, ∑ v, a v (c v + j) := Finset.sum_comm
    _ ≤ ∑ _j : ZMod 3, b := Finset.sum_le_sum (fun j _ => hshift j)
    _ = 3 * b := by simp
