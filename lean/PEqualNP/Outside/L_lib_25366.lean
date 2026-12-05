import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25366 :
  ∀ (n m m' m'' : ℕ) (f g : ℕ → ℕ) (B C : ℕ → Prop),
    (∀ q : ℕ, q < n → g q < n) →
    (∀ q q' : ℕ, q < n → q' < n → ¬ B (f q) → ¬ B (f q') → PEqualNP.UniformTemplate.adj m (f q) (f q') = PEqualNP.UniformTemplate.adj m' q q') →
    (∀ q q' : ℕ, q < n → q' < n → ¬ C (g q) → ¬ C (g q') → PEqualNP.UniformTemplate.adj m' (g q) (g q') = PEqualNP.UniformTemplate.adj m'' q q') →
    ∀ q q' : ℕ, q < n → q' < n → ¬ (B (f (g q)) ∨ C (g q)) → ¬ (B (f (g q')) ∨ C (g q')) →
      PEqualNP.UniformTemplate.adj m (f (g q)) (f (g q')) = PEqualNP.UniformTemplate.adj m'' q q' := by
  intro n m m' m'' f g B C hg H1 H2 q q' hq hq' h1 h2
  have a1 := not_or.mp h1
  have a2 := not_or.mp h2
  rw [H1 (g q) (g q') (hg q hq) (hg q' hq') a1.1 a2.1]
  exact H2 q q' hq hq' a1.2 a2.2
