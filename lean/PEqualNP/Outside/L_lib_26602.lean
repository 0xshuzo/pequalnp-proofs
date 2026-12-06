import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26602 : (
  let N : List (List ℕ) := [[1, 5], [2, 5, 6], [4, 6, 7], [2, 4], [0, 7], [3, 6], [3, 7], [0, 3]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hP0 : ∃ i, p i = 0 := ⟨0, hp0⟩
  have hQ3 : ∃ j, q j = 3 := ⟨0, hq0⟩
  have hPQ : ∀ v, (∃ i, p i = v) → (∃ j, q j = v) → False := by
    rintro v ⟨i, hi⟩ ⟨j, hj⟩
    exact hdisj i j (hi.trans hj.symm)
  have hPstep : ∀ v, (∃ i, p i = v) → ∃ w ∈ N.getD v [], ∃ i, p i = w := by
    rintro v ⟨i, hi⟩
    refine ⟨p (i + 1), ?_, i + 1, rfl⟩
    have h := (hstep i).1
    rwa [hi] at h
  have hQstep : ∀ v, (∃ j, q j = v) → ∃ w ∈ N.getD v [], ∃ j, q j = w := by
    rintro v ⟨j, hj⟩
    refine ⟨q (j + 1), ?_, j + 1, rfl⟩
    have h := (hstep j).2
    rwa [hj] at h
  have hP6_false : (∃ i, p i = 6) → False := by
    intro hP6
    obtain ⟨w, hw, hPw⟩ := hPstep 6 hP6
    simp [N] at hw
    rcases hw with rfl | rfl
    · exact hPQ 3 hPw hQ3
    · have hP7 : ∃ i, p i = 7 := hPw
      have hQ4_false : (∃ j, q j = 4) → False := by
        intro hQ4
        obtain ⟨u, hu, hQu⟩ := hQstep 4 hQ4
        simp [N] at hu
        rcases hu with rfl | rfl
        · exact hPQ 0 hP0 hQu
        · exact hPQ 7 hP7 hQu
      obtain ⟨u, hu, hQu⟩ := hQstep 3 hQ3
      simp [N] at hu
      rcases hu with rfl | rfl
      · obtain ⟨v, hv, hQv⟩ := hQstep 2 hQu
        simp [N] at hv
        rcases hv with rfl | rfl | rfl
        · exact hQ4_false hQv
        · exact hPQ 6 hP6 hQv
        · exact hPQ 7 hP7 hQv
      · exact hQ4_false hQu
  have hP5_false : (∃ i, p i = 5) → False := by
    intro hP5
    obtain ⟨w, hw, hPw⟩ := hPstep 5 hP5
    simp [N] at hw
    rcases hw with rfl | rfl
    · exact hPQ 3 hPw hQ3
    · exact hP6_false hPw
  obtain ⟨w, hw, hPw⟩ := hPstep 0 hP0
  simp [N] at hw
  rcases hw with rfl | rfl
  · obtain ⟨w1, hw1, hPw1⟩ := hPstep 1 hPw
    simp [N] at hw1
    rcases hw1 with rfl | rfl | rfl
    · obtain ⟨u, hu, hQu⟩ := hQstep 3 hQ3
      simp [N] at hu
      rcases hu with rfl | rfl
      · exact hPQ 2 hPw1 hQu
      · obtain ⟨v, hv, hQv⟩ := hQstep 4 hQu
        simp [N] at hv
        rcases hv with rfl | rfl
        · exact hPQ 0 hP0 hQv
        · obtain ⟨z, hz, hPz⟩ := hPstep 2 hPw1
          simp [N] at hz
          rcases hz with rfl | rfl | rfl
          · exact hPQ 4 hPz hQu
          · exact hP6_false hPz
          · exact hPQ 7 hPz hQv
    · exact hP5_false hPw1
    · exact hP6_false hPw1
  · exact hP5_false hPw
