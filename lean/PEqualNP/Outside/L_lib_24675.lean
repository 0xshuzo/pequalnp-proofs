import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24675 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (I K : Finset (Fin n)), 1 ≤ n →
  (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
  (∀ a b c d : Fin n, a ≠ c → b ≠ d → a ≠ d → adj a b = true → adj b c = true → adj c d = true →
    (adj a c = true ∨ adj b d = true ∨ adj a d = true)) →
  (∀ u ∈ I, ∀ v ∈ I, adj u v = false) → (∀ v, v ∉ I → ∃ u ∈ I, adj u v = true) →
  (∀ u ∈ K, ∀ v ∈ K, u ≠ v → adj u v = true) → (∀ v, v ∉ K → ∃ u ∈ K, adj u v = false) →
  ∃ v, v ∈ I ∧ v ∈ K := by
  intro n adj I K hn _ symmetric path independent maximalI clique maximalK
  by_contra noIntersection
  have excludesK (a : Fin n) (ha : a ∈ I) : a ∉ K := fun hak => noIntersection ⟨a, ha, hak⟩
  have excludesI (a : Fin n) (ha : a ∈ K) : a ∉ I := fun hai => noIntersection ⟨a, hai, ha⟩
  have nonempty : I.Nonempty := by
    let a : Fin n := ⟨0, by omega⟩
    by_cases ha : a ∈ I
    · exact ⟨a, ha⟩
    · obtain ⟨u, hu, _⟩ := maximalI a ha
      exact ⟨u, hu⟩
  let neighbours (a : Fin n) := K.filter fun v => adj a v = true
  obtain ⟨i, hi, largest⟩ := Finset.exists_max_image I (fun a => (neighbours a).card) nonempty
  obtain ⟨k, hk, ki⟩ := maximalK i (excludesK i hi)
  obtain ⟨j, hj, jk⟩ := maximalI k (excludesI k hk)
  have ik : adj i k = false := (symmetric i k).trans ki
  have kj : adj k j = true := (symmetric k j).trans jk
  have contained : neighbours i ⊆ neighbours j := by
    intro x hx
    obtain ⟨hxK, ix⟩ := Finset.mem_filter.mp hx
    by_cases jx : adj j x = true
    · exact Finset.mem_filter.mpr ⟨hxK, jx⟩
    · exfalso
      have xk : x ≠ k := by
        intro eq
        simp [eq, ik] at ix
      have ij : i ≠ j := by
        intro eq
        simp [← eq, ik] at jk
      have xj : adj x j = false := by
        rw [symmetric x j]
        cases value : adj j x <;> simp_all
      have iNeK : i ≠ k := fun eq => excludesK i hi (eq.symm ▸ hk)
      have xNeJ : x ≠ j := fun eq => excludesI x hxK (eq.symm ▸ hj)
      have chord := path i x k j iNeK xNeJ ij ix (clique x hxK k hk xk) kj
      simp [ik, xj, independent i hi j hj] at chord
  have equal : neighbours i = neighbours j := Finset.eq_of_subset_of_card_le contained (largest j hj)
  have memJ : k ∈ neighbours j := Finset.mem_filter.mpr ⟨hk, jk⟩
  have memI : k ∈ neighbours i := equal.symm ▸ memJ
  simp [neighbours, ik] at memI
