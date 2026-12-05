import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24690 : ∀ (l : List ℕ) (x i : ℕ),
  PEqualNP.UniformTemplate.getRel l 0 = PEqualNP.UniformTemplate.getRel l 1 ∧
  (l.length < i → PEqualNP.UniformTemplate.getRel l i = 0) ∧
  (1 ≤ i → i ≤ l.length → PEqualNP.UniformTemplate.getRel (l ++ [x]) i = PEqualNP.UniformTemplate.getRel l i) ∧
  PEqualNP.UniformTemplate.getRel (l ++ [x]) (l.length + 1) = x := by
  intro l x i
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h
    unfold PEqualNP.UniformTemplate.getRel
    rw [List.getD_eq_default]
    omega
  · intro h1 h2
    unfold PEqualNP.UniformTemplate.getRel
    rw [List.getD_append]
    omega
  · unfold PEqualNP.UniformTemplate.getRel
    simp
