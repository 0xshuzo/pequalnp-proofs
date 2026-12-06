import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_28220 : (
  let N : List (List ℕ) := [[3, 4, 6], [9, 10, 11], [15, 16], [1, 4, 5], [2, 5, 6], [1, 6, 7], [2, 7, 8], [1, 2, 8], [1, 2], [2, 10, 11, 14], [0, 11, 12], [2, 12, 13], [0, 13, 14], [0, 2, 14], [0, 2], [0, 16, 17], [1, 17, 18], [0, 18, 19], [0, 1, 19], [0, 1]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 9 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  intro N
  rintro ⟨p, q, hs0, ht0, hstep, hdisj⟩
  have cp : ∀ v, (∃ i, p i = v) → ∃ w ∈ N.getD v [], ∃ i, p i = w := fun v ⟨i, hi⟩ => ⟨p (i + 1), hi ▸ (hstep i).1, i + 1, rfl⟩
  have cq : ∀ v, (∃ i, q i = v) → ∃ w ∈ N.getD v [], ∃ i, q i = w := fun v ⟨i, hi⟩ => ⟨q (i + 1), hi ▸ (hstep i).2, i + 1, rfl⟩
  by_cases hp3 : (∃ i, p i = 3)
  · by_cases hq9 : (∃ i, q i = 9)
    · by_cases hq3 : (∃ i, q i = 3)
      · obtain ⟨i, hi⟩ := hp3
        obtain ⟨j, hj⟩ := hq3
        exact hdisj i j (hi.trans hj.symm)
      · by_cases hp9 : (∃ i, p i = 9)
        · obtain ⟨i, hi⟩ := hp9
          obtain ⟨j, hj⟩ := hq9
          exact hdisj i j (hi.trans hj.symm)
        · by_cases hq0 : (∃ i, q i = 0)
          · by_cases hp0 : (∃ i, p i = 0)
            · obtain ⟨i, hi⟩ := hp0
              obtain ⟨j, hj⟩ := hq0
              exact hdisj i j (hi.trans hj.symm)
            · by_cases hp1 : (∃ i, p i = 1)
              · by_cases hq1 : (∃ i, q i = 1)
                · obtain ⟨i, hi⟩ := hp1
                  obtain ⟨j, hj⟩ := hq1
                  exact hdisj i j (hi.trans hj.symm)
                · by_cases hq2 : (∃ i, q i = 2)
                  · by_cases hp2 : (∃ i, p i = 2)
                    · obtain ⟨i, hi⟩ := hp2
                      obtain ⟨j, hj⟩ := hq2
                      exact hdisj i j (hi.trans hj.symm)
                    · by_cases hp14 : (∃ i, p i = 14)
                      · obtain ⟨w, hw, hwm⟩ := cp 14 hp14
                        have hw' : w = 0 ∨ w = 2 := by simpa [N] using hw
                        rcases hw' with rfl | rfl
                        · exact hp0 hwm
                        · exact hp2 hwm
                      · by_cases hp13 : (∃ i, p i = 13)
                        · obtain ⟨w, hw, hwm⟩ := cp 13 hp13
                          have hw' : w = 0 ∨ w = 2 ∨ w = 14 := by simpa [N] using hw
                          rcases hw' with rfl | rfl | rfl
                          · exact hp0 hwm
                          · exact hp2 hwm
                          · exact hp14 hwm
                        · by_cases hp12 : (∃ i, p i = 12)
                          · obtain ⟨w, hw, hwm⟩ := cp 12 hp12
                            have hw' : w = 0 ∨ w = 13 ∨ w = 14 := by simpa [N] using hw
                            rcases hw' with rfl | rfl | rfl
                            · exact hp0 hwm
                            · exact hp13 hwm
                            · exact hp14 hwm
                          · by_cases hp11 : (∃ i, p i = 11)
                            · obtain ⟨w, hw, hwm⟩ := cp 11 hp11
                              have hw' : w = 2 ∨ w = 12 ∨ w = 13 := by simpa [N] using hw
                              rcases hw' with rfl | rfl | rfl
                              · exact hp2 hwm
                              · exact hp12 hwm
                              · exact hp13 hwm
                            · by_cases hp10 : (∃ i, p i = 10)
                              · obtain ⟨w, hw, hwm⟩ := cp 10 hp10
                                have hw' : w = 0 ∨ w = 11 ∨ w = 12 := by simpa [N] using hw
                                rcases hw' with rfl | rfl | rfl
                                · exact hp0 hwm
                                · exact hp11 hwm
                                · exact hp12 hwm
                              · obtain ⟨w, hw, hwm⟩ := cp 1 hp1
                                have hw' : w = 9 ∨ w = 10 ∨ w = 11 := by simpa [N] using hw
                                rcases hw' with rfl | rfl | rfl
                                · exact hp9 hwm
                                · exact hp10 hwm
                                · exact hp11 hwm
                  · by_cases hq8 : (∃ i, q i = 8)
                    · obtain ⟨w, hw, hwm⟩ := cq 8 hq8
                      have hw' : w = 1 ∨ w = 2 := by simpa [N] using hw
                      rcases hw' with rfl | rfl
                      · exact hq1 hwm
                      · exact hq2 hwm
                    · by_cases hq7 : (∃ i, q i = 7)
                      · obtain ⟨w, hw, hwm⟩ := cq 7 hq7
                        have hw' : w = 1 ∨ w = 2 ∨ w = 8 := by simpa [N] using hw
                        rcases hw' with rfl | rfl | rfl
                        · exact hq1 hwm
                        · exact hq2 hwm
                        · exact hq8 hwm
                      · by_cases hq6 : (∃ i, q i = 6)
                        · obtain ⟨w, hw, hwm⟩ := cq 6 hq6
                          have hw' : w = 2 ∨ w = 7 ∨ w = 8 := by simpa [N] using hw
                          rcases hw' with rfl | rfl | rfl
                          · exact hq2 hwm
                          · exact hq7 hwm
                          · exact hq8 hwm
                        · by_cases hq4 : (∃ i, q i = 4)
                          · by_cases hq5 : (∃ i, q i = 5)
                            · by_cases hp4 : (∃ i, p i = 4)
                              · obtain ⟨i, hi⟩ := hp4
                                obtain ⟨j, hj⟩ := hq4
                                exact hdisj i j (hi.trans hj.symm)
                              · obtain ⟨w, hw, hwm⟩ := cq 5 hq5
                                have hw' : w = 1 ∨ w = 6 ∨ w = 7 := by simpa [N] using hw
                                rcases hw' with rfl | rfl | rfl
                                · exact hq1 hwm
                                · exact hq6 hwm
                                · exact hq7 hwm
                            · obtain ⟨w, hw, hwm⟩ := cq 4 hq4
                              have hw' : w = 2 ∨ w = 5 ∨ w = 6 := by simpa [N] using hw
                              rcases hw' with rfl | rfl | rfl
                              · exact hq2 hwm
                              · exact hq5 hwm
                              · exact hq6 hwm
                          · obtain ⟨w, hw, hwm⟩ := cq 0 hq0
                            have hw' : w = 3 ∨ w = 4 ∨ w = 6 := by simpa [N] using hw
                            rcases hw' with rfl | rfl | rfl
                            · exact hq3 hwm
                            · exact hq4 hwm
                            · exact hq6 hwm
              · by_cases hp19 : (∃ i, p i = 19)
                · obtain ⟨w, hw, hwm⟩ := cp 19 hp19
                  have hw' : w = 0 ∨ w = 1 := by simpa [N] using hw
                  rcases hw' with rfl | rfl
                  · exact hp0 hwm
                  · exact hp1 hwm
                · by_cases hp18 : (∃ i, p i = 18)
                  · obtain ⟨w, hw, hwm⟩ := cp 18 hp18
                    have hw' : w = 0 ∨ w = 1 ∨ w = 19 := by simpa [N] using hw
                    rcases hw' with rfl | rfl | rfl
                    · exact hp0 hwm
                    · exact hp1 hwm
                    · exact hp19 hwm
                  · by_cases hp17 : (∃ i, p i = 17)
                    · obtain ⟨w, hw, hwm⟩ := cp 17 hp17
                      have hw' : w = 0 ∨ w = 18 ∨ w = 19 := by simpa [N] using hw
                      rcases hw' with rfl | rfl | rfl
                      · exact hp0 hwm
                      · exact hp18 hwm
                      · exact hp19 hwm
                    · by_cases hp16 : (∃ i, p i = 16)
                      · obtain ⟨w, hw, hwm⟩ := cp 16 hp16
                        have hw' : w = 1 ∨ w = 17 ∨ w = 18 := by simpa [N] using hw
                        rcases hw' with rfl | rfl | rfl
                        · exact hp1 hwm
                        · exact hp17 hwm
                        · exact hp18 hwm
                      · by_cases hp15 : (∃ i, p i = 15)
                        · obtain ⟨w, hw, hwm⟩ := cp 15 hp15
                          have hw' : w = 0 ∨ w = 16 ∨ w = 17 := by simpa [N] using hw
                          rcases hw' with rfl | rfl | rfl
                          · exact hp0 hwm
                          · exact hp16 hwm
                          · exact hp17 hwm
                        · by_cases hp2 : (∃ i, p i = 2)
                          · obtain ⟨w, hw, hwm⟩ := cp 2 hp2
                            have hw' : w = 15 ∨ w = 16 := by simpa [N] using hw
                            rcases hw' with rfl | rfl
                            · exact hp15 hwm
                            · exact hp16 hwm
                          · by_cases hp8 : (∃ i, p i = 8)
                            · obtain ⟨w, hw, hwm⟩ := cp 8 hp8
                              have hw' : w = 1 ∨ w = 2 := by simpa [N] using hw
                              rcases hw' with rfl | rfl
                              · exact hp1 hwm
                              · exact hp2 hwm
                            · by_cases hp7 : (∃ i, p i = 7)
                              · obtain ⟨w, hw, hwm⟩ := cp 7 hp7
                                have hw' : w = 1 ∨ w = 2 ∨ w = 8 := by simpa [N] using hw
                                rcases hw' with rfl | rfl | rfl
                                · exact hp1 hwm
                                · exact hp2 hwm
                                · exact hp8 hwm
                              · by_cases hp6 : (∃ i, p i = 6)
                                · obtain ⟨w, hw, hwm⟩ := cp 6 hp6
                                  have hw' : w = 2 ∨ w = 7 ∨ w = 8 := by simpa [N] using hw
                                  rcases hw' with rfl | rfl | rfl
                                  · exact hp2 hwm
                                  · exact hp7 hwm
                                  · exact hp8 hwm
                                · by_cases hp5 : (∃ i, p i = 5)
                                  · obtain ⟨w, hw, hwm⟩ := cp 5 hp5
                                    have hw' : w = 1 ∨ w = 6 ∨ w = 7 := by simpa [N] using hw
                                    rcases hw' with rfl | rfl | rfl
                                    · exact hp1 hwm
                                    · exact hp6 hwm
                                    · exact hp7 hwm
                                  · by_cases hp4 : (∃ i, p i = 4)
                                    · obtain ⟨w, hw, hwm⟩ := cp 4 hp4
                                      have hw' : w = 2 ∨ w = 5 ∨ w = 6 := by simpa [N] using hw
                                      rcases hw' with rfl | rfl | rfl
                                      · exact hp2 hwm
                                      · exact hp5 hwm
                                      · exact hp6 hwm
                                    · obtain ⟨w, hw, hwm⟩ := cp 3 hp3
                                      have hw' : w = 1 ∨ w = 4 ∨ w = 5 := by simpa [N] using hw
                                      rcases hw' with rfl | rfl | rfl
                                      · exact hp1 hwm
                                      · exact hp4 hwm
                                      · exact hp5 hwm
          · by_cases hq2 : (∃ i, q i = 2)
            · by_cases hp2 : (∃ i, p i = 2)
              · obtain ⟨i, hi⟩ := hp2
                obtain ⟨j, hj⟩ := hq2
                exact hdisj i j (hi.trans hj.symm)
              · by_cases hp1 : (∃ i, p i = 1)
                · by_cases hq1 : (∃ i, q i = 1)
                  · obtain ⟨i, hi⟩ := hp1
                    obtain ⟨j, hj⟩ := hq1
                    exact hdisj i j (hi.trans hj.symm)
                  · by_cases hq19 : (∃ i, q i = 19)
                    · obtain ⟨w, hw, hwm⟩ := cq 19 hq19
                      have hw' : w = 0 ∨ w = 1 := by simpa [N] using hw
                      rcases hw' with rfl | rfl
                      · exact hq0 hwm
                      · exact hq1 hwm
                    · by_cases hq18 : (∃ i, q i = 18)
                      · obtain ⟨w, hw, hwm⟩ := cq 18 hq18
                        have hw' : w = 0 ∨ w = 1 ∨ w = 19 := by simpa [N] using hw
                        rcases hw' with rfl | rfl | rfl
                        · exact hq0 hwm
                        · exact hq1 hwm
                        · exact hq19 hwm
                      · by_cases hq17 : (∃ i, q i = 17)
                        · obtain ⟨w, hw, hwm⟩ := cq 17 hq17
                          have hw' : w = 0 ∨ w = 18 ∨ w = 19 := by simpa [N] using hw
                          rcases hw' with rfl | rfl | rfl
                          · exact hq0 hwm
                          · exact hq18 hwm
                          · exact hq19 hwm
                        · by_cases hq16 : (∃ i, q i = 16)
                          · obtain ⟨w, hw, hwm⟩ := cq 16 hq16
                            have hw' : w = 1 ∨ w = 17 ∨ w = 18 := by simpa [N] using hw
                            rcases hw' with rfl | rfl | rfl
                            · exact hq1 hwm
                            · exact hq17 hwm
                            · exact hq18 hwm
                          · by_cases hq15 : (∃ i, q i = 15)
                            · obtain ⟨w, hw, hwm⟩ := cq 15 hq15
                              have hw' : w = 0 ∨ w = 16 ∨ w = 17 := by simpa [N] using hw
                              rcases hw' with rfl | rfl | rfl
                              · exact hq0 hwm
                              · exact hq16 hwm
                              · exact hq17 hwm
                            · obtain ⟨w, hw, hwm⟩ := cq 2 hq2
                              have hw' : w = 15 ∨ w = 16 := by simpa [N] using hw
                              rcases hw' with rfl | rfl
                              · exact hq15 hwm
                              · exact hq16 hwm
                · by_cases hp8 : (∃ i, p i = 8)
                  · obtain ⟨w, hw, hwm⟩ := cp 8 hp8
                    have hw' : w = 1 ∨ w = 2 := by simpa [N] using hw
                    rcases hw' with rfl | rfl
                    · exact hp1 hwm
                    · exact hp2 hwm
                  · by_cases hp7 : (∃ i, p i = 7)
                    · obtain ⟨w, hw, hwm⟩ := cp 7 hp7
                      have hw' : w = 1 ∨ w = 2 ∨ w = 8 := by simpa [N] using hw
                      rcases hw' with rfl | rfl | rfl
                      · exact hp1 hwm
                      · exact hp2 hwm
                      · exact hp8 hwm
                    · by_cases hp6 : (∃ i, p i = 6)
                      · obtain ⟨w, hw, hwm⟩ := cp 6 hp6
                        have hw' : w = 2 ∨ w = 7 ∨ w = 8 := by simpa [N] using hw
                        rcases hw' with rfl | rfl | rfl
                        · exact hp2 hwm
                        · exact hp7 hwm
                        · exact hp8 hwm
                      · by_cases hp5 : (∃ i, p i = 5)
                        · obtain ⟨w, hw, hwm⟩ := cp 5 hp5
                          have hw' : w = 1 ∨ w = 6 ∨ w = 7 := by simpa [N] using hw
                          rcases hw' with rfl | rfl | rfl
                          · exact hp1 hwm
                          · exact hp6 hwm
                          · exact hp7 hwm
                        · by_cases hp4 : (∃ i, p i = 4)
                          · obtain ⟨w, hw, hwm⟩ := cp 4 hp4
                            have hw' : w = 2 ∨ w = 5 ∨ w = 6 := by simpa [N] using hw
                            rcases hw' with rfl | rfl | rfl
                            · exact hp2 hwm
                            · exact hp5 hwm
                            · exact hp6 hwm
                          · obtain ⟨w, hw, hwm⟩ := cp 3 hp3
                            have hw' : w = 1 ∨ w = 4 ∨ w = 5 := by simpa [N] using hw
                            rcases hw' with rfl | rfl | rfl
                            · exact hp1 hwm
                            · exact hp4 hwm
                            · exact hp5 hwm
            · by_cases hq14 : (∃ i, q i = 14)
              · obtain ⟨w, hw, hwm⟩ := cq 14 hq14
                have hw' : w = 0 ∨ w = 2 := by simpa [N] using hw
                rcases hw' with rfl | rfl
                · exact hq0 hwm
                · exact hq2 hwm
              · by_cases hq13 : (∃ i, q i = 13)
                · obtain ⟨w, hw, hwm⟩ := cq 13 hq13
                  have hw' : w = 0 ∨ w = 2 ∨ w = 14 := by simpa [N] using hw
                  rcases hw' with rfl | rfl | rfl
                  · exact hq0 hwm
                  · exact hq2 hwm
                  · exact hq14 hwm
                · by_cases hq12 : (∃ i, q i = 12)
                  · obtain ⟨w, hw, hwm⟩ := cq 12 hq12
                    have hw' : w = 0 ∨ w = 13 ∨ w = 14 := by simpa [N] using hw
                    rcases hw' with rfl | rfl | rfl
                    · exact hq0 hwm
                    · exact hq13 hwm
                    · exact hq14 hwm
                  · by_cases hq11 : (∃ i, q i = 11)
                    · obtain ⟨w, hw, hwm⟩ := cq 11 hq11
                      have hw' : w = 2 ∨ w = 12 ∨ w = 13 := by simpa [N] using hw
                      rcases hw' with rfl | rfl | rfl
                      · exact hq2 hwm
                      · exact hq12 hwm
                      · exact hq13 hwm
                    · by_cases hq10 : (∃ i, q i = 10)
                      · obtain ⟨w, hw, hwm⟩ := cq 10 hq10
                        have hw' : w = 0 ∨ w = 11 ∨ w = 12 := by simpa [N] using hw
                        rcases hw' with rfl | rfl | rfl
                        · exact hq0 hwm
                        · exact hq11 hwm
                        · exact hq12 hwm
                      · obtain ⟨w, hw, hwm⟩ := cq 9 hq9
                        have hw' : w = 2 ∨ w = 10 ∨ w = 11 ∨ w = 14 := by simpa [N] using hw
                        rcases hw' with rfl | rfl | rfl | rfl
                        · exact hq2 hwm
                        · exact hq10 hwm
                        · exact hq11 hwm
                        · exact hq14 hwm
    · exact hq9 ⟨0, ht0⟩
  · exact hp3 ⟨0, hs0⟩
