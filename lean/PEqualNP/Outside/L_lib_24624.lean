import Mathlib

theorem PEqualNP.Outside.L_lib_24624 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool), 0 < n →
  (∀ u v, adj u v = adj v u) →
  (¬ ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true) →
  ∃ r : Fin 3 → Fin n, ∀ v, ∃ i, adj v (r i) = false := by
  intro n adj hn hsym hno
  let r0 : Fin n := ⟨0, hn⟩
  by_cases h1 : ∃ r1, adj r0 r1 = true
  · obtain ⟨r1, h01⟩ := h1
    by_cases h2 : ∃ r2, adj r0 r2 = true ∧ adj r1 r2 = true
    · obtain ⟨r2, h02, h12⟩ := h2
      refine ⟨![r0, r1, r2], fun v => ?_⟩
      by_contra hv
      push_neg at hv
      have a0 : adj v r0 = true := by simpa using hv 0
      have a1 : adj v r1 = true := by simpa using hv 1
      have a2 : adj v r2 = true := by simpa using hv 2
      have b0 : adj r0 v = true := by rw [hsym]; exact a0
      have b1 : adj r1 v = true := by rw [hsym]; exact a1
      have b2 : adj r2 v = true := by rw [hsym]; exact a2
      have h10 : adj r1 r0 = true := by rw [hsym]; exact h01
      have h20 : adj r2 r0 = true := by rw [hsym]; exact h02
      have h21 : adj r2 r1 = true := by rw [hsym]; exact h12
      apply hno
      refine ⟨![r0, r1, r2, v], ?_⟩
      clear hno hv hsym
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · push_neg at h2
      refine ⟨![r0, r1, r1], fun v => ?_⟩
      by_cases hv0 : adj v r0 = true
      · by_cases hv1 : adj v r1 = true
        · exfalso
          have b0 : adj r0 v = true := by rw [hsym]; exact hv0
          have b1 : adj r1 v = true := by rw [hsym]; exact hv1
          exact h2 v b0 b1
        · exact ⟨1, by simpa using hv1⟩
      · exact ⟨0, by simpa using hv0⟩
  · push_neg at h1
    refine ⟨![r0, r0, r0], fun v => ⟨0, ?_⟩⟩
    have := h1 v
    rw [hsym] at this
    simpa using this
