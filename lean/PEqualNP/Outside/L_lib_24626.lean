import Mathlib

namespace PEqualNP.Outside.L_lib_24626

theorem reps :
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

theorem colour :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (r : Fin 3 → Fin n),
  (∀ u v, adj u v = adj v u) →
  (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
  (∀ v, ∃ i, adj v (r i) = false) →
  ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v := by
  intro n adj r hsym htr hall
  have key : ∀ v, adj v (r (if adj v (r 0) = false then 0 else if adj v (r 1) = false then 1 else 2)) = false := by
    intro v
    obtain ⟨i, hi⟩ := hall v
    split_ifs with h0 h1
    · exact h0
    · exact h1
    · fin_cases i <;> simp_all
  refine ⟨fun v => if adj v (r 0) = false then 0 else if adj v (r 1) = false then 1 else 2, ?_⟩
  intro u v huv heq
  have h1 := key u
  have h2 := key v
  beta_reduce at heq
  rw [heq] at h1
  have h2' : adj (r (if adj v (r 0) = false then 0 else if adj v (r 1) = false then 1 else 2)) v = false := by
    rw [hsym]; exact h2
  have := htr _ _ _ h1 h2'
  rw [this] at huv
  exact Bool.false_ne_true huv

end PEqualNP.Outside.L_lib_24626

theorem PEqualNP.Outside.L_lib_24626 :
∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u v, adj u v = adj v u) → (∀ u, adj u u = false) →
  (∀ x y z, adj x y = false → adj y z = false → adj x z = false) →
  (¬ ∃ c : Fin n → Fin 3, ∀ u v, adj u v = true → c u ≠ c v) →
  ∃ f : Fin 4 → Fin n, ∀ i j, i ≠ j → adj (f i) (f j) = true := by
  intro n adj hsym hirr htr hnc
  by_contra hno
  apply hnc
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨fun v => Fin.elim0 v, fun u _ _ => Fin.elim0 u⟩
  · obtain ⟨r, hr⟩ := PEqualNP.Outside.L_lib_24626.reps n adj hn hsym hno
    exact PEqualNP.Outside.L_lib_24626.colour n adj r hsym htr hr
