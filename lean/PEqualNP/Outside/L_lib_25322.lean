import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25322 : (
  ∀ (n m : ℕ) (c : ℕ → ZMod 3) (p0 p1 p2 : ℕ), p0 < n → p1 < n → p2 < n →
    (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c u ≠ c v) →
    PEqualNP.UniformTemplate.adj m p0 p1 = true → PEqualNP.UniformTemplate.adj m p1 p2 = true → PEqualNP.UniformTemplate.adj m p0 p2 = true →
    ∃ c2 : ℕ → ZMod 3, c2 p0 = 0 ∧ c2 p1 = 1 ∧ c2 p2 = 2 ∧
      (∀ u v : ℕ, u < n → v < n → PEqualNP.UniformTemplate.adj m u v = true → c2 u ≠ c2 v) ∧
      ∀ u v w : ℕ, c u + c v + c w = 0 → c2 u + c2 v + c2 w = 0
  ) := by
  intro n m c p0 p1 p2 h0 h1 h2 hp h01 h12 h02
  have d01 : c p0 ≠ c p1 := hp _ _ h0 h1 h01
  have d12 : c p1 ≠ c p2 := hp _ _ h1 h2 h12
  have d02 : c p0 ≠ c p2 := hp _ _ h0 h2 h02
  have key : ∀ x0 x1 x2 : ZMod 3, x0 ≠ x1 → x1 ≠ x2 → x0 ≠ x2 →
      (x1 - x0) * (x1 - x0) = 1 ∧ (x1 - x0) * (x2 - x0) = 2 := by decide
  have hne : c p1 - c p0 ≠ 0 := sub_ne_zero.mpr (Ne.symm d01)
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨fun u => (c p1 - c p0) * (c u - c p0), ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact (key _ _ _ d01 d12 d02).1
  · exact (key _ _ _ d01 d12 d02).2
  · intro u v hu hv hadj heq
    apply hp u v hu hv hadj
    have := mul_left_cancel₀ hne heq
    simpa using this
  · intro u v w h
    dsimp only
    have e : (c p1 - c p0) * (c u - c p0) + (c p1 - c p0) * (c v - c p0) + (c p1 - c p0) * (c w - c p0)
        = (c p1 - c p0) * ((c u + c v + c w) - 3 * c p0) := by ring
    rw [e, h, h3]
    simp
