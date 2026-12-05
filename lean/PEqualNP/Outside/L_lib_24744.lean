import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24744 : (
  ∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (r : Fin n → ℕ),
    (∀ u v, adj u v = adj v u) →
    (∀ u v, adj u v = true → r u ≠ r v) →
    (∀ v x y, x ≠ y → adj v x = true → adj v y = true → r v < r x → r v < r y → adj x y = true) →
    ((∃ c : Fin n → Fin k, ∀ u v, adj u v = true → c u ≠ c v) ↔
     ¬ ∃ f : Fin (k + 1) → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true)
  ) := by
  intro n k adj r hsym hr hpeo
  have hirr : ∀ u, adj u u = false := by
    intro u
    by_contra h
    exact hr u u (by simpa using h) rfl
  constructor
  · rintro ⟨c, hc⟩ ⟨f, hf⟩
    have hinj : Function.Injective (c ∘ f) := by
      intro i j hij
      by_contra hne
      exact hc (f i) (f j) (hf i j hne) hij
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  · intro hno
    have hk : ∀ x : Fin n, 0 < k := by
      intro x
      by_contra h
      obtain rfl : k = 0 := by omega
      apply hno
      refine ⟨fun _ => x, ?_⟩
      intro i j hij
      exact absurd (Fin.ext (by omega)) hij
    have key : ∀ s : Finset (Fin n), ∃ c : Fin n → Fin k,
        ∀ u ∈ s, ∀ v ∈ s, adj u v = true → c u ≠ c v := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        by_cases hs : s.Nonempty
        · obtain ⟨v, hv, hmin⟩ := s.exists_min_image r hs
          obtain ⟨c, hc⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
          have hfree : ∃ col : Fin k, ∀ u ∈ s.erase v, adj v u = true → c u ≠ col := by
            by_contra hcon
            push Not at hcon
            choose g hgs hga hgc using hcon
            have hgr : ∀ a, r v < r (g a) := by
              intro a
              have h1 := hmin (g a) (Finset.mem_of_mem_erase (hgs a))
              have h2 := hr v (g a) (hga a)
              omega
            apply hno
            refine ⟨Fin.cons v g, ?_⟩
            intro i j hij
            induction i using Fin.cases with
            | zero =>
              induction j using Fin.cases with
              | zero => exact absurd rfl hij
              | succ b => simpa using hga b
            | succ a =>
              induction j using Fin.cases with
              | zero => simpa [hsym (g a) v] using hga a
              | succ b =>
                have hab : a ≠ b := fun h => hij (by rw [h])
                have hne : g a ≠ g b := by
                  intro h
                  apply hab
                  rw [← hgc a, ← hgc b, h]
                simpa using hpeo v (g a) (g b) hne (hga a) (hga b) (hgr a) (hgr b)
          obtain ⟨col, hcol⟩ := hfree
          refine ⟨Function.update c v col, ?_⟩
          intro u hu w hw huw
          by_cases huv : u = v
          · subst huv
            have hwv : w ≠ u := by
              rintro rfl; simp [hirr] at huw
            rw [Function.update_self, Function.update_of_ne hwv]
            exact (hcol w (Finset.mem_erase.2 ⟨hwv, hw⟩) huw).symm
          · by_cases hwv : w = v
            · subst hwv
              rw [Function.update_self, Function.update_of_ne huv]
              exact hcol u (Finset.mem_erase.2 ⟨huv, hu⟩) (by rw [hsym]; exact huw)
            · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
              exact hc u (Finset.mem_erase.2 ⟨huv, hu⟩) w (Finset.mem_erase.2 ⟨hwv, hw⟩) huw
        · refine ⟨fun x => ⟨0, hk x⟩, ?_⟩
          intro u hu
          exact absurd ⟨u, hu⟩ hs
    obtain ⟨c, hc⟩ := key Finset.univ
    exact ⟨c, fun u v h => hc u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩
