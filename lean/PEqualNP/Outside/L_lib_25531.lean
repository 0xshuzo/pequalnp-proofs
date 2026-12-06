import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25531 : ∀ (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
  (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
          p i1 = p i ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = D i ∧
          p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
        (∃ i1 : ℕ, i1 < i ∧ ∃ q : Fin n → Fin n,
          p i = (fun u => q (p i1 u)) ∧ ∀ u v, D i1 u v = true → D i u v = true))) →
  ∀ i, i < len → ¬ ∃ c : Fin n → Fin 3,
    (∀ u v : Fin n, p i u = p i v → c u = c v) ∧ ∀ u v : Fin n, D i u v = true → c u ≠ c v := by
  intro n len D p hstep i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi ⟨c, hcp, hcD⟩
    rcases hstep i hi with ⟨f, hf⟩ | ⟨i1, i2, hi1, hi2, a, b, hp1, hD1, hD2, hp2⟩ | ⟨i1, hi1, q, hp1, hD1⟩
    · have hex : ∀ x : Fin 4, ∃ u : Fin n, p i u = f x := by
        intro x
        let y : Fin 4 := if x = 0 then 1 else 0
        have hxy : x ≠ y := by
          fin_cases x <;> decide
        rcases hf x y hxy with ⟨u, _, hu, _, _⟩
        exact ⟨u, hu⟩
      let g : Fin 4 → Fin n := fun x => Classical.choose (hex x)
      have hg : ∀ x : Fin 4, p i (g x) = f x := fun x => Classical.choose_spec (hex x)
      have hinj : Function.Injective (fun x : Fin 4 => c (g x)) := by
        intro x y hxy
        by_contra hne
        rcases hf x y hne with ⟨u, v, hu, hv, huv⟩
        have h1 : c (g x) = c u := hcp (g x) u ((hg x).trans hu.symm)
        have h2 : c (g y) = c v := hcp (g y) v ((hg y).trans hv.symm)
        exact hcD u v huv (h1.symm.trans (hxy.trans h2))
      have hcard := Fintype.card_le_of_injective (fun x : Fin 4 => c (g x)) hinj
      simp at hcard
    · by_cases hab : c a = c b
      · refine ih i2 hi2 (Nat.lt_trans hi2 hi) ⟨c, ?_, ?_⟩
        · intro u v huv
          rw [hp2] at huv
          dsimp only at huv
          split_ifs at huv with h1 h2 h2
          · exact (hcp u b h1).trans (hcp v b h2).symm
          · exact (hcp u b h1).trans (hab.symm.trans (hcp a v huv))
          · exact (hcp u a huv).trans (hab.trans (hcp v b h2).symm)
          · exact hcp u v huv
        · rw [hD2]
          exact hcD
      · refine ih i1 hi1 (Nat.lt_trans hi1 hi) ⟨c, ?_, ?_⟩
        · rw [hp1]
          exact hcp
        · intro u v huv
          rw [hD1] at huv
          dsimp only at huv
          split_ifs at huv with h
          · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hab
            · exact Ne.symm hab
          · exact hcD u v huv
    · refine ih i1 hi1 (Nat.lt_trans hi1 hi) ⟨c, ?_, ?_⟩
      · intro u v huv
        exact hcp u v (by rw [hp1]; exact congrArg q huv)
      · intro u v huv
        exact hcD u v (hD1 u v huv)
