import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25039 : ∀ (n m : ℕ) (c S : ℕ → Bool) (p : ℕ → ℕ), 1 ≤ n →
  (∀ v u1 u2 u3 : ℕ, v < n → u1 < n → u2 < n → u3 < n → c v = false →
    u1 ≠ u2 → u1 ≠ u3 → u2 ≠ u3 →
    PEqualNP.UniformTemplate.adj m v u1 = true → PEqualNP.UniformTemplate.adj m v u2 = true → PEqualNP.UniformTemplate.adj m v u3 = true →
    (c u1 = true ∨ p v ≤ p u1) → (c u2 = true ∨ p v ≤ p u2) → (c u3 = true ∨ p v ≤ p u3) → False) →
  (∀ v : ℕ, v < n → (∀ a b d : ℕ, d < b → b < a → a < n → PEqualNP.UniformTemplate.adj m v a = true → PEqualNP.UniformTemplate.adj m v b = true → PEqualNP.UniformTemplate.adj m v d = true →
      (S a = true ∨ S b = true ∨ S d = true)) → S v = true) →
  ∀ x : ℕ, x < n → c x = false → S x = true := by
  intro n m c S p _ hnbrs hclose
  have bounded : ∀ k : ℕ, ∀ v : ℕ, p v < k → v < n → c v = false → S v = true := by
    intro k
    induction k with
    | zero =>
      intro v hv
      exact (Nat.not_lt_zero _ hv).elim
    | succ k ih =>
      intro v hr hv hc
      apply hclose v hv
      intro a b d hdb hba han hadjA hadjB hadjD
      have hbn := Nat.lt_trans hba han
      have hdn := Nat.lt_trans hdb hbn
      have exceptional (u : ℕ) (hun : u < n) (hs : S u ≠ true) :
          c u = true ∨ p v ≤ p u := by
        by_cases hm : c u = true
        · exact Or.inl hm
        · have hzero : c u = false := by
            cases he : c u <;> simp_all
          by_cases ht : p u < p v
          · have huk : p u < k := Nat.lt_of_lt_of_le ht (Nat.le_of_lt_succ hr)
            exact (hs (ih u huk hun hzero)).elim
          · exact Or.inr (Nat.le_of_not_gt ht)
      by_cases ha : S a = true
      · exact Or.inl ha
      by_cases hb : S b = true
      · exact Or.inr (Or.inl hb)
      by_cases hd : S d = true
      · exact Or.inr (Or.inr hd)
      exact (hnbrs v a b d hv han hbn hdn hc
        (Nat.ne_of_gt hba) (Nat.ne_of_gt (Nat.lt_trans hdb hba)) (Nat.ne_of_gt hdb)
        hadjA hadjB hadjD (exceptional a han ha) (exceptional b hbn hb)
        (exceptional d hdn hd)).elim
  intro x hx hc
  exact bounded (p x + 1) x (Nat.lt_succ_self _) hx hc
