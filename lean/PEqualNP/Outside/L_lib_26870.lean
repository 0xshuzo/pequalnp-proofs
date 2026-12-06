import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_26870 : (
  let N : List (List ℕ) := [[2, 3], [0, 2], [3, 4, 5], [1, 2, 4], [0, 1, 3], [0, 3, 4, 6], [0, 1, 3, 4]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hP1 : ∃ i, p i = 1 := ⟨0, hp0⟩
  have hQ5 : ∃ j, q j = 5 := ⟨0, hq0⟩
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
  obtain ⟨w0, hw0, hn0⟩ := hPstep 1 hP1
  simp [N] at hw0
  rcases hw0 with rfl | rfl
  · have hP0 : ∃ i, p i = 0 := hn0
    obtain ⟨w1, hw1, hn1⟩ := hQstep 5 hQ5
    simp [N] at hw1
    rcases hw1 with rfl | rfl | rfl | rfl
    · exact hPQ 0 hP0 hn1
    · have hQ3 : ∃ j, q j = 3 := hn1
      obtain ⟨w2, hw2, hn2⟩ := hPstep 0 hP0
      simp [N] at hw2
      rcases hw2 with rfl | rfl
      · have hP2 : ∃ i, p i = 2 := hn2
        obtain ⟨w3, hw3, hn3⟩ := hPstep 2 hP2
        simp [N] at hw3
        rcases hw3 with rfl | rfl | rfl
        · exact hPQ 3 hn3 hQ3
        · have hP4 : ∃ i, p i = 4 := hn3
          obtain ⟨w4, hw4, hn4⟩ := hQstep 3 hQ3
          simp [N] at hw4
          rcases hw4 with rfl | rfl | rfl
          · exact hPQ 1 hP1 hn4
          · exact hPQ 2 hP2 hn4
          · exact hPQ 4 hP4 hn4
        · exact hPQ 5 hn3 hQ5
      · exact hPQ 3 hn2 hQ3
    · have hQ4 : ∃ j, q j = 4 := hn1
      obtain ⟨w5, hw5, hn5⟩ := hQstep 4 hQ4
      simp [N] at hw5
      rcases hw5 with rfl | rfl | rfl
      · exact hPQ 0 hP0 hn5
      · exact hPQ 1 hP1 hn5
      · have hQ3 : ∃ j, q j = 3 := hn5
        obtain ⟨w6, hw6, hn6⟩ := hPstep 0 hP0
        simp [N] at hw6
        rcases hw6 with rfl | rfl
        · have hP2 : ∃ i, p i = 2 := hn6
          obtain ⟨w7, hw7, hn7⟩ := hPstep 2 hP2
          simp [N] at hw7
          rcases hw7 with rfl | rfl | rfl
          · exact hPQ 3 hn7 hQ3
          · exact hPQ 4 hn7 hQ4
          · exact hPQ 5 hn7 hQ5
        · exact hPQ 3 hn6 hQ3
    · have hQ6 : ∃ j, q j = 6 := hn1
      obtain ⟨w8, hw8, hn8⟩ := hQstep 6 hQ6
      simp [N] at hw8
      rcases hw8 with rfl | rfl | rfl | rfl
      · exact hPQ 0 hP0 hn8
      · exact hPQ 1 hP1 hn8
      · have hQ3 : ∃ j, q j = 3 := hn8
        obtain ⟨w9, hw9, hn9⟩ := hPstep 0 hP0
        simp [N] at hw9
        rcases hw9 with rfl | rfl
        · have hP2 : ∃ i, p i = 2 := hn9
          obtain ⟨w10, hw10, hn10⟩ := hPstep 2 hP2
          simp [N] at hw10
          rcases hw10 with rfl | rfl | rfl
          · exact hPQ 3 hn10 hQ3
          · have hP4 : ∃ i, p i = 4 := hn10
            obtain ⟨w11, hw11, hn11⟩ := hQstep 3 hQ3
            simp [N] at hw11
            rcases hw11 with rfl | rfl | rfl
            · exact hPQ 1 hP1 hn11
            · exact hPQ 2 hP2 hn11
            · exact hPQ 4 hP4 hn11
          · exact hPQ 5 hn10 hQ5
        · exact hPQ 3 hn9 hQ3
      · have hQ4 : ∃ j, q j = 4 := hn8
        obtain ⟨w12, hw12, hn12⟩ := hQstep 4 hQ4
        simp [N] at hw12
        rcases hw12 with rfl | rfl | rfl
        · exact hPQ 0 hP0 hn12
        · exact hPQ 1 hP1 hn12
        · have hQ3 : ∃ j, q j = 3 := hn12
          obtain ⟨w13, hw13, hn13⟩ := hPstep 0 hP0
          simp [N] at hw13
          rcases hw13 with rfl | rfl
          · have hP2 : ∃ i, p i = 2 := hn13
            obtain ⟨w14, hw14, hn14⟩ := hPstep 2 hP2
            simp [N] at hw14
            rcases hw14 with rfl | rfl | rfl
            · exact hPQ 3 hn14 hQ3
            · exact hPQ 4 hn14 hQ4
            · exact hPQ 5 hn14 hQ5
          · exact hPQ 3 hn13 hQ3
  · have hP2 : ∃ i, p i = 2 := hn0
    obtain ⟨w15, hw15, hn15⟩ := hPstep 2 hP2
    simp [N] at hw15
    rcases hw15 with rfl | rfl | rfl
    · have hP3 : ∃ i, p i = 3 := hn15
      obtain ⟨w16, hw16, hn16⟩ := hQstep 5 hQ5
      simp [N] at hw16
      rcases hw16 with rfl | rfl | rfl | rfl
      · have hQ0 : ∃ j, q j = 0 := hn16
        obtain ⟨w17, hw17, hn17⟩ := hQstep 0 hQ0
        simp [N] at hw17
        rcases hw17 with rfl | rfl
        · exact hPQ 2 hP2 hn17
        · exact hPQ 3 hP3 hn17
      · exact hPQ 3 hP3 hn16
      · have hQ4 : ∃ j, q j = 4 := hn16
        obtain ⟨w18, hw18, hn18⟩ := hQstep 4 hQ4
        simp [N] at hw18
        rcases hw18 with rfl | rfl | rfl
        · have hQ0 : ∃ j, q j = 0 := hn18
          obtain ⟨w19, hw19, hn19⟩ := hQstep 0 hQ0
          simp [N] at hw19
          rcases hw19 with rfl | rfl
          · exact hPQ 2 hP2 hn19
          · exact hPQ 3 hP3 hn19
        · exact hPQ 1 hP1 hn18
        · exact hPQ 3 hP3 hn18
      · have hQ6 : ∃ j, q j = 6 := hn16
        obtain ⟨w20, hw20, hn20⟩ := hQstep 6 hQ6
        simp [N] at hw20
        rcases hw20 with rfl | rfl | rfl | rfl
        · have hQ0 : ∃ j, q j = 0 := hn20
          obtain ⟨w21, hw21, hn21⟩ := hQstep 0 hQ0
          simp [N] at hw21
          rcases hw21 with rfl | rfl
          · exact hPQ 2 hP2 hn21
          · exact hPQ 3 hP3 hn21
        · exact hPQ 1 hP1 hn20
        · exact hPQ 3 hP3 hn20
        · have hQ4 : ∃ j, q j = 4 := hn20
          obtain ⟨w22, hw22, hn22⟩ := hQstep 4 hQ4
          simp [N] at hw22
          rcases hw22 with rfl | rfl | rfl
          · have hQ0 : ∃ j, q j = 0 := hn22
            obtain ⟨w23, hw23, hn23⟩ := hQstep 0 hQ0
            simp [N] at hw23
            rcases hw23 with rfl | rfl
            · exact hPQ 2 hP2 hn23
            · exact hPQ 3 hP3 hn23
          · exact hPQ 1 hP1 hn22
          · exact hPQ 3 hP3 hn22
    · have hP4 : ∃ i, p i = 4 := hn15
      obtain ⟨w24, hw24, hn24⟩ := hQstep 5 hQ5
      simp [N] at hw24
      rcases hw24 with rfl | rfl | rfl | rfl
      · have hQ0 : ∃ j, q j = 0 := hn24
        obtain ⟨w25, hw25, hn25⟩ := hQstep 0 hQ0
        simp [N] at hw25
        rcases hw25 with rfl | rfl
        · exact hPQ 2 hP2 hn25
        · have hQ3 : ∃ j, q j = 3 := hn25
          obtain ⟨w26, hw26, hn26⟩ := hQstep 3 hQ3
          simp [N] at hw26
          rcases hw26 with rfl | rfl | rfl
          · exact hPQ 1 hP1 hn26
          · exact hPQ 2 hP2 hn26
          · exact hPQ 4 hP4 hn26
      · have hQ3 : ∃ j, q j = 3 := hn24
        obtain ⟨w27, hw27, hn27⟩ := hQstep 3 hQ3
        simp [N] at hw27
        rcases hw27 with rfl | rfl | rfl
        · exact hPQ 1 hP1 hn27
        · exact hPQ 2 hP2 hn27
        · exact hPQ 4 hP4 hn27
      · exact hPQ 4 hP4 hn24
      · have hQ6 : ∃ j, q j = 6 := hn24
        obtain ⟨w28, hw28, hn28⟩ := hQstep 6 hQ6
        simp [N] at hw28
        rcases hw28 with rfl | rfl | rfl | rfl
        · have hQ0 : ∃ j, q j = 0 := hn28
          obtain ⟨w29, hw29, hn29⟩ := hQstep 0 hQ0
          simp [N] at hw29
          rcases hw29 with rfl | rfl
          · exact hPQ 2 hP2 hn29
          · have hQ3 : ∃ j, q j = 3 := hn29
            obtain ⟨w30, hw30, hn30⟩ := hQstep 3 hQ3
            simp [N] at hw30
            rcases hw30 with rfl | rfl | rfl
            · exact hPQ 1 hP1 hn30
            · exact hPQ 2 hP2 hn30
            · exact hPQ 4 hP4 hn30
        · exact hPQ 1 hP1 hn28
        · have hQ3 : ∃ j, q j = 3 := hn28
          obtain ⟨w31, hw31, hn31⟩ := hQstep 3 hQ3
          simp [N] at hw31
          rcases hw31 with rfl | rfl | rfl
          · exact hPQ 1 hP1 hn31
          · exact hPQ 2 hP2 hn31
          · exact hPQ 4 hP4 hn31
        · exact hPQ 4 hP4 hn28
    · exact hPQ 5 hn15 hQ5
