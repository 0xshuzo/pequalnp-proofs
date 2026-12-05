import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24568

-- One-colour pairs through v correspond to neighbours of v with the colour of v.
theorem through_v {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ x y, adj x y = adj y x)
    (hl : ∀ x, adj x x = false) (d : Fin n → Fin 3) (v : Fin n) :
    (Finset.univ.filter fun y : Fin n => adj v y = true ∧ d y = d v).card =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        (p.1 < p.2 ∧ adj p.1 p.2 = true ∧ d p.1 = d p.2) ∧ (p.1 = v ∨ p.2 = v)).card := by
  apply Finset.card_nbij' (fun y => if v < y then (v, y) else (y, v))
    (fun p => if p.1 = v then p.2 else p.1)
  · intro y hy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢
    obtain ⟨ha, hc⟩ := hy
    have hne : y ≠ v := by
      rintro rfl
      rw [hl] at ha
      exact Bool.false_ne_true ha
    split_ifs with hlt
    · exact ⟨⟨hlt, ha, hc.symm⟩, Or.inl rfl⟩
    · have hlt' : y < v := lt_of_le_of_ne (not_lt.mp hlt) hne
      exact ⟨⟨hlt', by rw [hs]; exact ha, hc⟩, Or.inr rfl⟩
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
    obtain ⟨⟨_, ha, hc⟩, hv⟩ := hp
    split_ifs with h1
    · rw [h1] at ha hc
      exact ⟨ha, hc.symm⟩
    · have h2 : p.2 = v := hv.resolve_left h1
      rw [h2] at ha hc
      exact ⟨by rw [hs]; exact ha, hc⟩
  · intro y _
    by_cases h : v < y
    · simp [h]
    · simp only [h, ↓reduceIte]
      split_ifs with h2
      · exact h2.symm
      · rfl
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp
    obtain ⟨⟨hlt, _, _⟩, hv⟩ := hp
    obtain ⟨a, b⟩ := p
    simp only at hlt hv
    by_cases h1 : a = v
    · have hvb : v < b := by rw [← h1]; exact hlt
      simp [h1, hvb]
    · have h2 : b = v := hv.resolve_left h1
      have hav : ¬ v < a := by
        rw [← h2]
        exact not_lt.mpr hlt.le
      simp [h1, h2, hav]

-- Split the one-colour pair count of a colouring d at the vertex v.
theorem split_at {n : ℕ} (adj : Fin n → Fin n → Bool) (hs : ∀ x y, adj x y = adj y x)
    (hl : ∀ x, adj x x = false) (d : Fin n → Fin 3) (v : Fin n) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ d p.1 = d p.2).card =
      (Finset.univ.filter fun p : Fin n × Fin n =>
        (p.1 < p.2 ∧ adj p.1 p.2 = true ∧ d p.1 = d p.2) ∧ ¬ (p.1 = v ∨ p.2 = v)).card +
      (Finset.univ.filter fun y : Fin n => adj v y = true ∧ d y = d v).card := by
  rw [through_v adj hs hl d v]
  rw [← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ d p.1 = d p.2)
    (fun p : Fin n × Fin n => ¬ (p.1 = v ∨ p.2 = v))]
  rw [Finset.filter_filter, Finset.filter_filter]
  simp only [not_not]

end PEqualNP.Outside.L_lib_24568

theorem PEqualNP.Outside.L_lib_24568 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin 3) (v : Fin n) (b : Fin 3),
  (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧
      (if p.1 = v then b else c p.1) = (if p.2 = v then b else c p.2)).card +
    (Finset.univ.filter fun y : Fin n => adj v y = true ∧ c y = c v).card =
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2).card +
    (Finset.univ.filter fun y : Fin n => adj v y = true ∧ c y = b).card := by
  intro n adj c v b hs hl
  have h1 := PEqualNP.Outside.L_lib_24568.split_at adj hs hl (fun x => if x = v then b else c x) v
  have h2 := PEqualNP.Outside.L_lib_24568.split_at adj hs hl c v
  beta_reduce at h1
  have hout : (Finset.univ.filter fun p : Fin n × Fin n =>
      (p.1 < p.2 ∧ adj p.1 p.2 = true ∧
        (if p.1 = v then b else c p.1) = (if p.2 = v then b else c p.2)) ∧ ¬ (p.1 = v ∨ p.2 = v)) =
      Finset.univ.filter fun p : Fin n × Fin n =>
        (p.1 < p.2 ∧ adj p.1 p.2 = true ∧ c p.1 = c p.2) ∧ ¬ (p.1 = v ∨ p.2 = v) := by
    apply Finset.filter_congr
    intro p _
    by_cases hp1 : p.1 = v
    · simp [hp1]
    · by_cases hp2 : p.2 = v
      · simp [hp2]
      · simp [hp1, hp2]
  have hnb : (Finset.univ.filter fun y : Fin n => adj v y = true ∧
      (if y = v then b else c y) = (if v = v then b else c v)) =
      Finset.univ.filter fun y : Fin n => adj v y = true ∧ c y = b := by
    apply Finset.filter_congr
    intro y _
    by_cases hy : y = v
    · subst hy
      simp [hl]
    · simp [hy]
  rw [h1, h2, hout, hnb]
  omega
