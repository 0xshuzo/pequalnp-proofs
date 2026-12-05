import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24551 : (
  ∀ (n : ℕ) (Adj : Fin n → Fin n → Prop) (u v : Fin n) (a b : ZMod 3),
    (∀ x y, Adj x y → Adj y x) →
    (∀ x, ¬ Adj x x) →
    (∀ x y z, Adj x y → Adj y z → ¬ Adj x z) →
    Adj u v → a ≠ b →
    ∀ (w : Fin n) (z : ZMod 3),
      (∀ R : Fin n → ZMod 3 → Prop, R u a → R v b →
        (∀ w' x y p q, Adj w' x → Adj w' y → R x p → R y q → p ≠ q → R w' (-(p + q))) →
        R w z) ↔
      ((w = u ∧ z = a) ∨ (w = v ∧ z = b))
  ) := by
  intro n Adj u v a b _hsym _hirr htf huv _hab w z
  constructor
  · intro h
    refine h (fun x c => (x = u ∧ c = a) ∨ (x = v ∧ c = b))
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) ?_
    intro w' x y p q hwx hwy hx hy hpq
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hpq
    · exact absurd hwy (htf w' x y hwx huv)
    · exact absurd hwx (htf w' y x hwy huv)
    · exact absurd rfl hpq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) R hua hvb _
    · exact hua
    · exact hvb
