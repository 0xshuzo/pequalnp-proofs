import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24634 : (∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  (∀ a b, adj a b = true → ∃ c : Fin n → Fin 3,
     ∀ u v, adj u v = true → ¬ (u = a ∧ v = b) → ¬ (u = b ∧ v = a) → c u ≠ c v) →
  ∀ v w, adj v w = true → 3 ≤ (Finset.univ.filter fun y : Fin n => adj v y = true).card) := by
  intro n adj symm loopless uncolourable minimal v w hvw
  by_contra! hsmall
  obtain ⟨c, proper⟩ := minimal v w hvw
  let neighbours := Finset.univ.filter fun y : Fin n => adj v y = true
  have hlt : (neighbours.image c).card < (Finset.univ : Finset (Fin 3)).card := by
    exact lt_of_le_of_lt Finset.card_image_le (by simpa [neighbours] using hsmall)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have fresh (y : Fin n) (hy : adj v y = true) : k ≠ c y := by
    intro heq
    apply hk
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, heq.symm⟩
  apply uncolourable
  refine ⟨fun x => if x = v then k else c x, ?_⟩
  intro x y hxy
  by_cases hx : x = v
  · subst x
    have hy : y ≠ v := by
      rintro rfl
      simp [loopless] at hxy
    simpa [hy] using fresh y hxy
  · by_cases hy : y = v
    · subst y
      simpa [hx] using (fresh x ((symm v x).trans hxy)).symm
    · simpa [hx, hy] using proper x y hxy (fun h => hx h.1) (fun h => hy h.2)
