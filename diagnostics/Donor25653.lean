import PEqualNP.Outside.L_meta_25646

theorem PEqualNP.Outside.L_meta_25653 : ¬ (∃ (n m : ℕ) (G : Fin n → Fin m → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit),
  let nbrR := fun (sourceRow : Fin n) => Finset.univ.filter (fun destCol : Fin m => G sourceRow destCol = false)
  let nbrC := fun (sourceCol : Fin m) => Finset.univ.filter (fun destRow : Fin n => G destRow sourceCol = false)
  (∀ a, 2 ≤ (nbrR a).card) ∧ (∀ c, 2 ≤ (nbrC c).card) ∧
  (∀ a b, a ≠ b → ((nbrR a) ∩ (nbrR b)).card ≤ 1) ∧
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.Represents.Represents G C ∧
  (10 * C.size + 16 < 11 * (n + m) ∨
    (17 ≤ n + m ∧ 10 * C.size + 12 < 11 * (n + m)) ∨
    ((∀ a, 3 ≤ (nbrR a).card) ∧ (∀ c, 3 ≤ (nbrC c).card) ∧
      10 * C.size + 8 < 11 * (n + m)))) := by
  rintro ⟨n, m, G, C, h⟩
  obtain ⟨hr, hc, hp, hm, hrep, bad⟩ := h
  obtain ⟨small, large, dense⟩ :=
    PEqualNP.Outside.L_meta_25646 n m G C hr hc hp hm hrep
  rcases bad with h₁ | ⟨hn, h₂⟩ | ⟨hr₃, hc₃, h₃⟩
  · exact (Nat.not_lt_of_ge small) h₁
  · exact (Nat.not_lt_of_ge (large hn)) h₂
  · exact (Nat.not_lt_of_ge (dense hr₃ hc₃)) h₃
