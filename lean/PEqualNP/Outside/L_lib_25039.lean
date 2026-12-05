import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25039 : ∀ (n m : ℕ) (c S : ℕ → Bool) (p : ℕ → ℕ), 1 ≤ n →
  (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
    u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
    PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true → PEqualNP.UniformTemplate.adj m v u3 = true →
    (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) →
  (∀ v : ℕ, v < n → (∀ a b d : ℕ, d < b → b < a → a < n → PEqualNP.UniformTemplate.adj m v a = true → PEqualNP.UniformTemplate.adj m v b = true → PEqualNP.UniformTemplate.adj m v d = true →
      (S a = true ∨ S b = true ∨ S d = true)) → S v = true) →
  ∀ x : ℕ, x < n → c x = false → S x = true := by
  intro n m c S p _hn ranked closed
  suffices allRanks : ∀ r : ℕ, ∀ v : ℕ, p v = r → v < n → c v = false → S v = true by
    intro x hx hcx
    exact allRanks (p x) x rfl hx hcx
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hvr hv hcv
    apply closed v hv
    intro a b d hdb hba han ha hb hd
    have hbn : b < n := Nat.lt_trans hba han
    have hdn : d < n := Nat.lt_trans hdb hbn
    have high (u : ℕ) (hun : u < n) (hu : ¬ S u = true) : c u = true ∨ p v ≤ p u := by
      cases hcu : c u with
      | true => exact Or.inl rfl
      | false =>
        apply Or.inr
        by_contra h
        exact hu (ih (p u) (by omega) u rfl hun hcu)
    by_cases sa : S a = true
    · exact Or.inl sa
    by_cases sb : S b = true
    · exact Or.inr (Or.inl sb)
    by_cases sd : S d = true
    · exact Or.inr (Or.inr sd)
    exact False.elim (ranked v a b d hv han hbn hdn hcv (by omega) (by omega) (by omega)
      ha hb hd (high a han sa) (high b hbn sb) (high d hdn sd))
