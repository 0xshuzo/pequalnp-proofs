import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28327 : (
  let N : List (List ℕ) := [[5, 6], [8, 9], [11, 12], [13, 14], [0, 16], [1, 2, 6, 7], [1, 2, 7], [1, 2], [2, 3, 9, 10], [2, 3, 10], [2, 3], [3, 4, 12], [3, 4], [0, 4, 14, 15], [0, 4, 15], [0, 4], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdis⟩
  have hubs : ∀ S : ℕ → Prop, (∀ v, S v → ∃ w ∈ N.getD v [], S w) →
      (S 0 → S 1 ∨ S 2) ∧ (S 1 → S 2 ∨ S 3) ∧ (S 2 → S 3 ∨ S 4) ∧
      (S 3 → S 4 ∨ S 0) ∧ (S 4 → S 0 ∨ S 1) ∧ (S 5 → S 1 ∨ S 2) ∧ (S 10 → S 2 ∨ S 3) := by
    intro S g
    have h7 : S 7 → S 1 ∨ S 2 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 7 hs
      simp [N] at hw
      rcases hw with rfl | rfl <;> simp [hw']
    have h6 : S 6 → S 1 ∨ S 2 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 6 hs
      simp [N] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl hw'
      · exact Or.inr hw'
      · exact h7 hw'
    have h5 : S 5 → S 1 ∨ S 2 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 5 hs
      simp [N] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl hw'
      · exact Or.inr hw'
      · exact h6 hw'
      · exact h7 hw'
    have h10 : S 10 → S 2 ∨ S 3 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 10 hs
      simp [N] at hw
      rcases hw with rfl | rfl <;> simp [hw']
    have h9 : S 9 → S 2 ∨ S 3 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 9 hs
      simp [N] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl hw'
      · exact Or.inr hw'
      · exact h10 hw'
    have h8 : S 8 → S 2 ∨ S 3 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 8 hs
      simp [N] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inl hw'
      · exact Or.inr hw'
      · exact h9 hw'
      · exact h10 hw'
    have h12 : S 12 → S 3 ∨ S 4 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 12 hs
      simp [N] at hw
      rcases hw with rfl | rfl <;> simp [hw']
    have h11 : S 11 → S 3 ∨ S 4 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 11 hs
      simp [N] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inl hw'
      · exact Or.inr hw'
      · exact h12 hw'
    have h15 : S 15 → S 4 ∨ S 0 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 15 hs
      simp [N] at hw
      rcases hw with rfl | rfl
      · exact Or.inr hw'
      · exact Or.inl hw'
    have h14 : S 14 → S 4 ∨ S 0 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 14 hs
      simp [N] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inr hw'
      · exact Or.inl hw'
      · exact h15 hw'
    have h13 : S 13 → S 4 ∨ S 0 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 13 hs
      simp [N] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact Or.inr hw'
      · exact Or.inl hw'
      · exact h14 hw'
      · exact h15 hw'
    have h16 : S 16 → S 0 ∨ S 1 := fun hs => by
      obtain ⟨w, hw, hw'⟩ := g 16 hs
      simp [N] at hw
      rcases hw with rfl | rfl <;> simp [hw']
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_, fun hs => ?_, h5, h10⟩
    · obtain ⟨w, hw, hw'⟩ := g 0 hs
      simp [N] at hw
      rcases hw with rfl | rfl
      · exact h5 hw'
      · exact h6 hw'
    · obtain ⟨w, hw, hw'⟩ := g 1 hs
      simp [N] at hw
      rcases hw with rfl | rfl
      · exact h8 hw'
      · exact h9 hw'
    · obtain ⟨w, hw, hw'⟩ := g 2 hs
      simp [N] at hw
      rcases hw with rfl | rfl
      · exact h11 hw'
      · exact h12 hw'
    · obtain ⟨w, hw, hw'⟩ := g 3 hs
      simp [N] at hw
      rcases hw with rfl | rfl
      · exact h13 hw'
      · exact h14 hw'
    · obtain ⟨w, hw, hw'⟩ := g 4 hs
      simp [N] at hw
      rcases hw with rfl | rfl
      · exact Or.inl hw'
      · exact h16 hw'
  obtain ⟨a0, a1, a2, a3, a4, a5, -⟩ := hubs (fun v => ∃ i, p i = v)
    (by rintro v ⟨i, rfl⟩; exact ⟨_, (hstep i).1, i + 1, rfl⟩)
  obtain ⟨b0, b1, b2, b3, b4, -, b10⟩ := hubs (fun v => ∃ i, q i = v)
    (by rintro v ⟨i, rfl⟩; exact ⟨_, (hstep i).2, i + 1, rfl⟩)
  have d : ∀ v, (∃ i, p i = v) → ¬ (∃ j, q j = v) := by
    rintro v ⟨i, rfl⟩ ⟨j, hj⟩
    exact hdis i j hj.symm
  have s5 : ∃ i, p i = 5 := ⟨0, hp0⟩
  have t10 : ∃ i, q i = 10 := ⟨0, hq0⟩
  have d0 := d 0
  have d1 := d 1
  have d2 := d 2
  have d3 := d 3
  have d4 := d 4
  have ha := a5 s5
  have hb := b10 t10
  rcases ha with hA1s | hA2s
  · rcases hb with hB2s | hB3s
    · rcases a1 hA1s with hA1 | hA2
      · exact d2 hA1 hB2s
      · rcases a3 hA2 with hA3 | hA4
        · rcases b2 hB2s with hB5 | hB6
          · exact d3 hA2 hB5
          · exact d4 hA3 hB6
        · rcases b2 hB2s with hB7 | hB8
          · exact d3 hA2 hB7
          · rcases b4 hB8 with hB9 | hB10
            · exact d0 hA4 hB9
            · exact d1 hA1s hB10
    · rcases a1 hA1s with hA11 | hA12
      · rcases a2 hA11 with hA13 | hA14
        · exact d3 hA13 hB3s
        · rcases b3 hB3s with hB15 | hB16
          · exact d4 hA14 hB15
          · rcases b0 hB16 with hB17 | hB18
            · exact d1 hA1s hB17
            · exact d2 hA11 hB18
      · exact d3 hA12 hB3s
  · rcases hb with hB2s | hB3s
    · exact d2 hA2s hB2s
    · rcases a2 hA2s with hA19 | hA20
      · exact d3 hA19 hB3s
      · rcases a4 hA20 with hA21 | hA22
        · rcases b3 hB3s with hB23 | hB24
          · exact d4 hA20 hB23
          · exact d0 hA21 hB24
        · rcases b3 hB3s with hB25 | hB26
          · exact d4 hA20 hB25
          · rcases b0 hB26 with hB27 | hB28
            · exact d1 hA22 hB27
            · exact d2 hA2s hB28
