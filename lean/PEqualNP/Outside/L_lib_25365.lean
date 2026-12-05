import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25365 :
  ∀ (r n m m' s t : ℕ) (f : ℕ → ℕ) (B : ℕ → Prop), 1 ≤ n →
    (∀ q q' : ℕ, q < n → q' < n → f q = f q' → q = q') →
    (∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → PEqualNP.UniformTemplate.adj m (f q) (f q') = PEqualNP.UniformTemplate.adj m' q q') →
    (∀ a : ℕ, 1 ≤ a → a ≤ r → PEqualNP.UniformTemplate.dig n s a = f (PEqualNP.UniformTemplate.dig n t a) ∧ ¬ B (PEqualNP.UniformTemplate.dig n s a)) →
    ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      ((PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b ↔ PEqualNP.UniformTemplate.dig n t a = PEqualNP.UniformTemplate.dig n t b) ∧
       PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = PEqualNP.UniformTemplate.adj m' (PEqualNP.UniformTemplate.dig n t a) (PEqualNP.UniformTemplate.dig n t b)) := by
  intro r n m m' s t f B hn hinj hadj hd a b ha1 ha2 hb1 hb2
  have lt : ∀ x, PEqualNP.UniformTemplate.dig n t x < n := fun x => Nat.mod_lt _ (by omega)
  obtain ⟨ea, na⟩ := hd a ha1 ha2
  obtain ⟨eb, nb⟩ := hd b hb1 hb2
  refine ⟨⟨fun h => hinj _ _ (lt a) (lt b) (by rw [← ea, ← eb]; exact h), fun h => by rw [ea, eb, h]⟩, ?_⟩
  rw [ea] at na
  rw [eb] at nb
  rw [ea, eb]
  exact hadj _ _ (lt a) (lt b) na nb
