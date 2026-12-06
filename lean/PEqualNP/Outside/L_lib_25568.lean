import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25568 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (u v x y : Fin n),
  (∀ a : Fin n, adj a a = false) → (∀ a b : Fin n, adj a b = adj b a) →
  x ≠ y → adj u v = true → adj u x = true → adj v x = true →
  adj u y = true → adj v y = true → adj x y = false →
  ((∃ c : Fin n → Fin 3, ∀ a b : Fin n, adj a b = true → c a ≠ c b) ↔
   ∃ c : Fin n → Fin 3, ∀ a b : Fin n, a ≠ y → b ≠ y →
     (adj a b = true ∨ (a = x ∧ adj y b = true) ∨ (b = x ∧ adj a y = true)) → c a ≠ c b) := by
  intro n adj u v x y hirr hsym hxy huv hux hvx huy hvy hnxy
  have key : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide
  constructor
  · rintro ⟨c, hc⟩
    have hcu : c u ≠ c v := hc u v huv
    have hxu : c x ≠ c u := fun h => hc u x hux h.symm
    have hxv : c x ≠ c v := fun h => hc v x hvx h.symm
    have hyu : c y ≠ c u := fun h => hc u y huy h.symm
    have hyv : c y ≠ c v := fun h => hc v y hvy h.symm
    have hcxy : c x = c y := key (c u) (c v) (c x) (c y) hcu hxu hxv hyu hyv
    apply Exists.intro c
    intro a b ha hb h
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact hc a b h
    · rw [hcxy]; exact hc y b h
    · rw [hcxy]; exact hc a y h
  · rintro ⟨c, hc⟩
    apply Exists.intro (fun a => if a = y then c x else c a)
    intro a b h
    by_cases ha : a = y
    · by_cases hb : b = y
      · subst ha; subst hb; rw [hirr] at h; exact absurd h (by decide)
      · simp only [ha, hb, if_true, if_false]
        subst ha
        exact hc x b hxy hb (Or.inr (Or.inl ⟨rfl, h⟩))
    · by_cases hb : b = y
      · simp only [ha, hb, if_true, if_false]
        subst hb
        exact hc a x ha hxy (Or.inr (Or.inr ⟨rfl, h⟩))
      · simp only [ha, hb, if_false]
        exact hc a b ha hb (Or.inl h)
