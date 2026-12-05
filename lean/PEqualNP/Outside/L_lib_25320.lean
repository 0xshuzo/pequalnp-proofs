import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25320 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (a b : Fin n),
      (∀ u v, adj u v = adj v u) →
      let q : Fin n → Fin n := fun x => if x = b then a else x
      let adjQ : Fin n → Fin n → Prop := fun x y => ∃ u v : Fin n, q u = x ∧ q v = y ∧ adj u v = true
      ∀ x y, adjQ x y → adjQ y x := by
  intro n adj a b hsym q adjQ x y hxy
  obtain ⟨u, v, hu, hv, h⟩ := hxy
  exact ⟨v, u, hv, hu, (hsym v u).trans h⟩
