import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24813 :
    (∀ (n m : ℕ) (x : ℕ → ZMod 3),
  (∀ u v w : ℕ, u < n → v < n → w < n → PEqualNP.UniformTemplate.adj m u v = true → PEqualNP.UniformTemplate.adj m v w = true → PEqualNP.UniformTemplate.adj m u w = true → x u + x v + x w = 0) →
  ∀ a b c d : ℕ, a < n → b < n → c < n → d < n →
    PEqualNP.UniformTemplate.adj m a b = true → PEqualNP.UniformTemplate.adj m a c = true → PEqualNP.UniformTemplate.adj m a d = true → PEqualNP.UniformTemplate.adj m b c = true → PEqualNP.UniformTemplate.adj m b d = true → PEqualNP.UniformTemplate.adj m c d = true →
    x a = x b ∧ x b = x c ∧ x c = x d) := by
  intro n m x h a b c d ha hb hc hd hab hac had hbc hbd hcd
  have h1 := h a b c ha hb hc hab hbc hac
  have h2 := h a b d ha hb hd hab hbd had
  have h3 := h a c d ha hc hd hac hcd had
  have h4 := h b c d hb hc hd hbc hcd hbd
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h3 - h4
  · linear_combination h2 - h3
  · linear_combination h1 - h2
