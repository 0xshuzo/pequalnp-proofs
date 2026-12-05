import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24975 : (
  ∀ (n r m : ℕ) (rules : List PEqualNP.UniformTemplate.Rule) (s : List ℕ),
    (PEqualNP.UniformTemplate.round n r m rules s = s → ∀ k : ℕ, PEqualNP.UniformTemplate.iter n r m rules k s = s) ∧
    (∀ k : ℕ, PEqualNP.UniformTemplate.iter n r m rules (k + 1) (rules.map fun _ => 0) = PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0) →
      ∀ j : ℕ, PEqualNP.UniformTemplate.iter n r m rules (k + j) (rules.map fun _ => 0) = PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0))
  ) := by
  intro n r m rules s
  have add : ∀ (a b : ℕ) (x : List ℕ), PEqualNP.UniformTemplate.iter n r m rules (a + b) x =
      PEqualNP.UniformTemplate.iter n r m rules b (PEqualNP.UniformTemplate.iter n r m rules a x) := by
    intro a b
    induction a with
    | zero => intro x; simp [PEqualNP.UniformTemplate.iter]
    | succ a ih =>
      intro x
      rw [show a + 1 + b = (a + b) + 1 by omega]
      simp only [PEqualNP.UniformTemplate.iter]
      exact ih _
  have fixed : ∀ x : List ℕ, PEqualNP.UniformTemplate.round n r m rules x = x →
      ∀ k : ℕ, PEqualNP.UniformTemplate.iter n r m rules k x = x := by
    intro x hx k
    induction k with
    | zero => rfl
    | succ k ih => simp only [PEqualNP.UniformTemplate.iter]; rw [hx]; exact ih
  refine ⟨fixed s, ?_⟩
  intro k hk j
  have hr : PEqualNP.UniformTemplate.round n r m rules
      (PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0)) =
      PEqualNP.UniformTemplate.iter n r m rules k (rules.map fun _ => 0) := by
    have h1 := add k 1 (rules.map fun _ => 0)
    simp only [PEqualNP.UniformTemplate.iter] at h1
    rw [← h1]; exact hk
  rw [add k j]
  exact fixed _ hr j
