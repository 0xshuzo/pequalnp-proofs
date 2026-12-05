import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25317 :
  ∀ (n1 n2 m : ℕ) (adj1 : Fin n1 → Fin n1 → Bool) (adj2 : Fin n2 → Fin n2 → Bool)
    (f1 : Fin n1 → Fin m) (f2 : Fin n2 → Fin m) (x1 y1 : Fin n1) (x2 y2 : Fin n2),
    (∀ u, adj1 u u = false) → (∀ u, adj2 u u = false) →
    (∀ u v, f1 u = f1 v → u = v) → (∀ u v, f2 u = f2 v → u = v) →
    f1 y1 ≠ f2 y2 →
    let J : Fin m → Fin m → Prop := fun a b =>
      (∃ u v : Fin n1, adj1 u v = true ∧ ¬ (u = x1 ∧ v = y1) ∧ ¬ (u = y1 ∧ v = x1) ∧ f1 u = a ∧ f1 v = b) ∨
      (∃ u v : Fin n2, adj2 u v = true ∧ ¬ (u = x2 ∧ v = y2) ∧ ¬ (u = y2 ∧ v = x2) ∧ f2 u = a ∧ f2 v = b) ∨
      (a = f1 y1 ∧ b = f2 y2) ∨ (a = f2 y2 ∧ b = f1 y1)
    ∀ a : Fin m, ¬ J a a := by
  intro n1 n2 m adj1 adj2 f1 f2 x1 y1 x2 y2 hi1 hi2 hf1 hf2 hne
  dsimp only
  intro a hJ
  rcases hJ with ⟨u, v, huv, _, _, hu, hv⟩ | ⟨u, v, huv, _, _, hu, hv⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := hf1 u v (hu.trans hv.symm)
    subst this
    rw [hi1] at huv
    exact absurd huv (by decide)
  · have := hf2 u v (hu.trans hv.symm)
    subst this
    rw [hi2] at huv
    exact absurd huv (by decide)
  · exact hne (ha.symm.trans hb)
  · exact hne (hb.symm.trans ha)
