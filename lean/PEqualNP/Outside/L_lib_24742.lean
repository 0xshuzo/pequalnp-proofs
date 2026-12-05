import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24742 : ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (r : Fin n → ℕ),
  (∀ u v, adj u v = adj v u) →
  (∀ u v, adj u v = true → r u ≠ r v) →
  (∀ v, (Finset.univ.filter fun u : Fin n => adj v u = true ∧ r v < r u).card ≤ k) →
  ∃ c : Fin n → Fin (k + 1), ∀ u v, adj u v = true → c u ≠ c v := by
  classical
  intro n k adj r sym diff bound
  let Good (s : Finset (Fin n)) := ∃ c : Fin n → Fin (k+1),
    ∀ u ∈ s, ∀ v ∈ s, adj u v = true → c u ≠ c v
  have grow : ∀ m : ℕ, ∀ s : Finset (Fin n), s.card = m → Good s := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro s hs
      by_cases ne : s.Nonempty
      · let ranks := s.image r
        have hn : ranks.Nonempty := ne.image r
        obtain ⟨v,hv,he⟩ := Finset.mem_image.mp (Finset.min'_mem ranks hn)
        have least (u) (hu : u ∈ s) : r v ≤ r u := by
          rw [he]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem r hu)
        have lt : (s.erase v).card < m := hs ▸ Finset.card_erase_lt_of_mem hv
        obtain ⟨c,hc⟩ := ih _ lt (s.erase v) rfl
        let later := Finset.univ.filter fun u : Fin n => adj v u = true ∧ r v < r u
        let used := later.image c
        have hcsize : used.card ≤ k := le_trans Finset.card_image_le (bound v)
        have fresh : ∃ a : Fin (k+1), a ∉ used := by
          by_contra! h
          have sub : (Finset.univ : Finset (Fin (k+1))) ⊆ used := fun a _ => h a
          have sz := Finset.card_le_card sub
          simp only [Finset.card_univ, Fintype.card_fin] at sz
          omega
        obtain ⟨a,ha⟩ := fresh
        have avoid (u) (hu : u ∈ s) (edge : adj v u = true) : a ≠ c u := by
          intro eq
          apply ha
          rw [eq]
          apply Finset.mem_image_of_mem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge,lt_of_le_of_ne (least u hu) (diff _ _ edge)⟩
        refine ⟨fun u => if u = v then a else c u, ?_⟩
        intro x hx y hy edge
        by_cases xv : x = v
        · subst x
          have yv : y ≠ v := fun eq => diff v y edge (congrArg r eq.symm)
          simpa [yv] using avoid y hy edge
        · by_cases yv : y = v
          · subst y
            have rev : adj v x = true := (sym v x).trans edge
            simpa [xv] using (avoid x hx rev).symm
          · simpa [xv,yv] using hc x (Finset.mem_erase.mpr ⟨xv,hx⟩) y (Finset.mem_erase.mpr ⟨yv,hy⟩) edge
      · refine ⟨fun _ => 0, ?_⟩
        intro u hu
        exact (ne ⟨u,hu⟩).elim
  obtain ⟨c,hc⟩ := grow _ Finset.univ rfl
  exact ⟨c,fun u v h => hc u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩
