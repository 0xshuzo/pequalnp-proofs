import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25316 :
  ∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
    (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m) (x1 y1 : Fin n1) (x2 y2 : Fin n2),
    (∀ u v, adj1 u v = adj1 v u) → (∀ u v, adj2 u v = adj2 v u) →
    let J : Fin m → Fin m → Prop := fun a b =>
      (∃ u v : Fin n1, adj1 u v = true ∧ ¬ (u = x1 ∧ v = y1) ∧ ¬ (u = y1 ∧ v = x1) ∧ f1 u = a ∧ f1 v = b) ∨
      (∃ u v : Fin n2, adj2 u v = true ∧ ¬ (u = x2 ∧ v = y2) ∧ ¬ (u = y2 ∧ v = x2) ∧ f2 u = a ∧ f2 v = b) ∨
      (a = f1 y1 ∧ b = f2 y2) ∨ (a = f2 y2 ∧ b = f1 y1)
    ∀ a b : Fin m, J a b → J b a := by
  intro n1 n2 m adj1 adj2 f1 f2 x1 y1 x2 y2 hs1 hs2
  dsimp only
  intro a b hJ
  rcases hJ with ⟨u, v, huv, h1, h2, hu, hv⟩ | ⟨u, v, huv, h1, h2, hu, hv⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨v, u, by rw [hs1]; exact huv, fun ⟨e1, e2⟩ => h2 ⟨e2, e1⟩,
      fun ⟨e1, e2⟩ => h1 ⟨e2, e1⟩, hv, hu⟩
  · exact Or.inr (Or.inl ⟨v, u, by rw [hs2]; exact huv, fun ⟨e1, e2⟩ => h2 ⟨e2, e1⟩,
      fun ⟨e1, e2⟩ => h1 ⟨e2, e1⟩, hv, hu⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hb, ha⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hb, ha⟩))
