import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25029 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b x y : Fin n) (c : Fin n → Fin 3),
  adj a b = true → adj a x = true → adj b x = true → adj a y = true → adj b y = true →
  ((∀ u v, adj u v = true → c u ≠ c v) ↔
   (∀ u v, (adj u v = true ∨ (u = x ∧ adj y v = true) ∨ (v = x ∧ adj u y = true)) → c u ≠ c v))) := by
  intro n adj a b x y c hab hax hbx hay hby
  constructor
  · intro h u v huv
    have hxy : c x = c y := by
      have h1 := h a b hab
      have h2 := h a x hax
      have h3 := h b x hbx
      have h4 := h a y hay
      have h5 := h b y hby
      have aux : ∀ p q r s : Fin 3, p ≠ q → p ≠ r → q ≠ r → p ≠ s → q ≠ s → r = s := by decide
      exact aux _ _ _ _ h1 h2 h3 h4 h5
    rcases huv with huv | ⟨hux, hyv⟩ | ⟨hvx, huy⟩
    · exact h u v huv
    · rw [hux, hxy]
      exact h y v hyv
    · rw [hvx, hxy]
      exact h u y huy
  · intro h u v huv
    exact h u v (Or.inl huv)
