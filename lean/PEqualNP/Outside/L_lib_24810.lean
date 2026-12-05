import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24810 : (
  ∀ (n m : ℕ) (c : ℕ → ZMod 3), (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
    ∀ u v w : ℕ, u < n → v < n → w < n → PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v w = true → PEqualNP.UniformTemplate.adj m u w = true →
      c u + c v + c w = 0
  ) := by
  intro n m c hc u v w hu hv hw h1 h2 h3
  have key : ∀ a b d : ZMod 3, a ≠ b → b ≠ d → a ≠ d → a + b + d = 0 := by decide
  exact key _ _ _ (hc u v hu hv h1) (hc v w hv hw h2) (hc u w hu hw h3)
