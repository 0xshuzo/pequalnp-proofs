import Mathlib.Data.Fintype.Pigeonhole

theorem PEqualNP.Outside.L_lib_24727 : (
  ∀ (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool),
    (∀ i, i < len →
      ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → D i (f x) (f y) = true) ∨
        (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b c : Fin n, D i a c = true ∧
          D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
          D i2 = (fun u v => if (u = b ∧ v = c) ∨ (u = c ∧ v = b) then true else D i u v)))) →
    ∀ i, i < len → ¬ ∃ col : Fin n → Fin 3, ∀ u v, D i u v = true → col u ≠ col v
  ) := by
  intro n len D hsteps i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
      rintro hi ⟨col, hcol⟩
      obtain hbase | hstep := hsteps i hi
      · rcases hbase with ⟨f, hf⟩
        obtain ⟨x, y, hxy, hsame⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin 4 => col (f x)) (by simp)
        exact (hcol (f x) (f y) (hf x y hxy)) hsame
      · rcases hstep with ⟨i1, i2, hi1, hi2, a, b, c, hac, h1, h2⟩
        have extend {j : ℕ} {x y : Fin n} (hj : j < i) (hxy : col x ≠ col y)
            (hD : D j = (fun u v =>
              if (u = x ∧ v = y) ∨ (u = y ∧ v = x) then true else D i u v)) : False := by
          refine ih j hj (hj.trans hi) ⟨col, ?_⟩
          intro u v huv
          rw [hD] at huv
          by_cases hedge : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
          · rcases hedge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy
            · exact hxy.symm
          · exact hcol u v (by simpa [hedge] using huv)
        by_cases hab : col a = col b
        · exact extend hi2 (fun hbc => hcol a c hac (hab.trans hbc)) h2
        · exact extend hi1 hab h1
