import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25530 : ∀ (k n len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
  1 ≤ k → k ≤ 3 →
  (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ ψ : Fin n → Fin n,
          (∀ u v : Fin n, p i1 u = p i1 v → p i (ψ u) = p i (ψ v)) ∧
          (∀ u v : Fin n, D i1 u v = true → ∃ u' v' : Fin n, p i u' = p i (ψ u) ∧ p i v' = p i (ψ v) ∧ D i u' v' = true)))) →
  ∀ i, i < len → ¬ ∃ c : Fin n → Fin k,
    (∀ u v : Fin n, p i u = p i v → c u = c v) ∧ ∀ u v : Fin n, D i u v = true → c u ≠ c v := by
  intro k n len D p hk1 hk3 hL i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  rintro hi ⟨c, hcp, hcD⟩
  rcases hL i hi with ⟨f, hf⟩ | ⟨i1, i2, hi1, hi2, a, b, hp1, hD1, hD2, hp2⟩ | ⟨i1, hi1, ψ, hψp, hψD⟩
  · have hrep : ∀ x : Fin 4, ∃ u, p i u = f x := by
      intro x
      by_cases h : x = 0
      · obtain ⟨u, _, hu, _, _⟩ := hf x 1 (by rw [h]; decide)
        exact ⟨u, hu⟩
      · obtain ⟨u, _, hu, _, _⟩ := hf x 0 h
        exact ⟨u, hu⟩
    choose g hg using hrep
    have hinj : Function.Injective (fun x => c (g x)) := by
      intro x y hxy
      by_contra hne
      obtain ⟨u, v, hu, hv, hd⟩ := hf x y hne
      apply hcD u v hd
      rw [hcp u (g x) (by rw [hu, hg]), hcp v (g y) (by rw [hv, hg])]
      exact hxy
    have h4 := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at h4
    omega
  · have e2 : ∀ w, p i2 w = if p i w = p i b then p i a else p i w := fun w => by rw [hp2]
    have e1 : ∀ u v, D i1 u v = if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v :=
      fun u v => by rw [hD1]
    by_cases hab : c a = c b
    · refine ih i2 hi2 (by omega) ⟨c, ?_, ?_⟩
      · intro u v huv
        rw [e2 u, e2 v] at huv
        by_cases h1 : p i u = p i b <;> by_cases h2 : p i v = p i b
        · exact (hcp u b h1).trans (hcp v b h2).symm
        · rw [if_pos h1, if_neg h2] at huv
          rw [hcp u b h1, ← hab]
          exact hcp a v huv
        · rw [if_neg h1, if_pos h2] at huv
          rw [hcp u a huv, hab]
          exact (hcp v b h2).symm
        · rw [if_neg h1, if_neg h2] at huv
          exact hcp u v huv
      · intro u v huv
        rw [hD2] at huv
        exact hcD u v huv
    · refine ih i1 hi1 (by omega) ⟨c, ?_, ?_⟩
      · intro u v huv
        rw [hp1] at huv
        exact hcp u v huv
      · intro u v huv
        rw [e1] at huv
        by_cases h : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact fun e => hab e.symm
        · rw [if_neg h] at huv
          exact hcD u v huv
  · refine ih i1 hi1 (by omega) ⟨fun u => c (ψ u), fun u v huv => hcp _ _ (hψp u v huv), fun u v huv => ?_⟩
    obtain ⟨u', v', hu, hv, hd⟩ := hψD u v huv
    intro he
    apply hcD u' v' hd
    rw [hcp _ _ hu, hcp _ _ hv]
    exact he
