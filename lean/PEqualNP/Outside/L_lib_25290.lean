import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25290 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (T : Finset (Fin k)),
  (Finset.univ.filter fun c : Fin n → Fin k =>
      (∀ u v, adj u v = true → c u ≠ c v) ∧ Finset.image c Finset.univ = T).card =
  (Finset.univ.filter fun c : Fin n → Fin T.card =>
      (∀ u v, adj u v = true → c u ≠ c v) ∧ ∀ x : Fin T.card, ∃ u, c u = x).card := by
  classical
  intro n k adj T
  let e := T.orderIsoOfFin rfl
  symm
  apply Finset.card_bij (fun (c : Fin n → Fin T.card) _ (u : Fin n) => (e (c u)).val)
  · intro c hc
    obtain ⟨_, hp, ho⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro u v huv eq
      exact hp u v huv (e.injective (Subtype.ext eq))
    · ext x
      constructor
      · intro hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        exact (e (c u)).property
      · intro hx
        obtain ⟨u, hu⟩ := ho (e.symm ⟨x, hx⟩)
        exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, by simp [hu]⟩
  · intro a ha b hb eq
    funext u
    exact e.injective (Subtype.ext (congrFun eq u))
  · intro c hc
    obtain ⟨_, hp, hi⟩ := Finset.mem_filter.mp hc
    have hm (u : Fin n) : c u ∈ T := by
      rw [← hi]
      exact Finset.mem_image_of_mem c (Finset.mem_univ u)
    let d (u : Fin n) := e.symm ⟨c u, hm u⟩
    have hd (u : Fin n) : (e (d u)).val = c u := by simp [d]
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, funext hd⟩
    · intro u v huv eq
      exact hp u v huv (by rw [← hd u, ← hd v, eq])
    · intro x
      have hx : (e x).val ∈ Finset.image c Finset.univ := by rw [hi]; exact (e x).property
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hx
      exact ⟨u, e.injective (Subtype.ext ((hd u).trans hu))⟩
