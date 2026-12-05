import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24933 :
    ∀ (n len : ℕ) (D : ℕ → Fin n → Fin n → Bool) (p : ℕ → Fin n → Fin n),
      (∀ i, i < len →
        ((∃ f : Fin 4 → Fin n, ∀ x y, x ≠ y → ∃ u v : Fin n, p i u = f x ∧ p i v = f y ∧ D i u v = true) ∨
          (∃ i1 i2 : ℕ, i1 < i ∧ i2 < i ∧ ∃ a b : Fin n,
            p i1 = p i ∧
            D i1 = (fun u v => if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then true else D i u v) ∧
            D i2 = D i ∧
            p i2 = (fun u => if p i u = p i b then p i a else p i u)) ∨
          (∃ i1 : ℕ, i1 < i ∧ ∃ q : Fin n → Fin n,
            p i = (fun u => q (p i1 u)) ∧ ∀ u v, D i1 u v = true → D i u v = true))) →
      ∀ i, i < len → ¬ ∃ col : Fin n → Fin 3,
        ∀ u v, D i u v = true → col (p i u) ≠ col (p i v) := by
  intro n len D p step i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro il ⟨col, good⟩
    rcases step i il with ⟨f, hf⟩ | ⟨i1, i2, il1, il2, a, b, p1, D1, D2, p2⟩ |
      ⟨i1, il1, q, pq, dq⟩
    · have inj : Function.Injective (fun x : Fin 4 => col (f x)) := by
        intro x y eq
        by_contra ne
        obtain ⟨u, v, hu, hv, huv⟩ := hf x y ne
        exact good u v huv (by simpa only [hu, hv] using eq)
      have bound := Fintype.card_le_of_injective (fun x : Fin 4 => col (f x)) inj
      simp at bound
    · by_cases ab : col (p i a) = col (p i b)
      · apply ih i2 il2 (Nat.lt_trans il2 il)
        refine ⟨col, ?_⟩
        have changeP (u : Fin n) : col (p i2 u) = col (p i u) := by
          rw [p2]
          by_cases e : p i u = p i b
          · simpa [e] using ab
          · simp [e]
        intro u v huv
        rw [changeP, changeP]
        exact good u v (by simpa only [D2] using huv)
      · apply ih i1 il1 (Nat.lt_trans il1 il)
        refine ⟨col, ?_⟩
        intro u v huv
        rw [p1]
        rw [D1] at huv
        dsimp only at huv
        split at huv
        · rename_i e
          rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ab
          · exact Ne.symm ab
        · exact good u v huv
    · apply ih i1 il1 (Nat.lt_trans il1 il)
      refine ⟨fun x => col (q x), ?_⟩
      intro u v huv
      have ne := good u v (dq u v huv)
      simpa only [pq] using ne
