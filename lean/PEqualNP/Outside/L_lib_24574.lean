import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24574 : (
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3) (S : Finset (Fin n)),
    (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
    ((∀ x y, adj x y = true →
        (if x ∈ S then c x + 1 else c x) = (if y ∈ S then c y + 1 else c y) → c x = c y) ↔
     (∀ x y, x ∈ S → y ∉ S → adj x y = true → c y ≠ c x + 1))
  ) := by
  intro n adj c S hsymm _hirr
  have key : ∀ a : ZMod 3, a + 1 ≠ a := by decide
  constructor
  · intro h x y hx hy hadj heq
    have h1 : c x = c y := h x y hadj (by simp [hx, hy, heq])
    rw [heq] at h1; exact key (c x) h1.symm
  · intro h x y hadj heq
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ite_true, ite_false] at heq
    · exact add_right_cancel heq
    · exact absurd heq.symm (h x y hx hy hadj)
    · exact absurd heq (h y x hy hx (by rw [hsymm]; exact hadj))
    · exact heq
