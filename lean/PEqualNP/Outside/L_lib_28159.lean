import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_28159 : (
  let N : List (List ℕ) := [[1,10],[2,19],[3,12],[1,4],[5,14],[1,6],[7,16],[1,8],[9,18],[0,1],[3,11],[1,12],[4,13],[3,14],[6,15],[5,16],[11,17],[7,18],[11,19],[9,10]]
  ¬ (∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 14 ∧
        (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j))
  ) := by
  show ¬ (∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ ([[1,10],[2,19],[3,12],[1,4],[5,14],[1,6],[7,16],[1,8],[9,18],[0,1],[3,11],[1,12],[4,13],[3,14],[6,15],[5,16],[11,17],[7,18],[11,19],[9,10]] : List (List ℕ)).getD (p i) [] ∧ q (i + 1) ∈ ([[1,10],[2,19],[3,12],[1,4],[5,14],[1,6],[7,16],[1,8],[9,18],[0,1],[3,11],[1,12],[4,13],[3,14],[6,15],[5,16],[11,17],[7,18],[11,19],[9,10]] : List (List ℕ)).getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))
  intro h
  obtain ⟨p, q, a0, b0, hs, hd⟩ := h
  have sp0 : ∀ i, p i = 0 → p (i + 1) = 1 ∨ p (i + 1) = 10 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [1,10] := t; simp at u; exact u
  have sq0 : ∀ i, q i = 0 → q (i + 1) = 1 ∨ q (i + 1) = 10 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [1,10] := t; simp at u; exact u
  have sp1 : ∀ i, p i = 1 → p (i + 1) = 2 ∨ p (i + 1) = 19 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [2,19] := t; simp at u; exact u
  have sq1 : ∀ i, q i = 1 → q (i + 1) = 2 ∨ q (i + 1) = 19 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [2,19] := t; simp at u; exact u
  have sp2 : ∀ i, p i = 2 → p (i + 1) = 3 ∨ p (i + 1) = 12 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [3,12] := t; simp at u; exact u
  have sq2 : ∀ i, q i = 2 → q (i + 1) = 3 ∨ q (i + 1) = 12 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [3,12] := t; simp at u; exact u
  have sp3 : ∀ i, p i = 3 → p (i + 1) = 1 ∨ p (i + 1) = 4 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [1,4] := t; simp at u; exact u
  have sq3 : ∀ i, q i = 3 → q (i + 1) = 1 ∨ q (i + 1) = 4 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [1,4] := t; simp at u; exact u
  have sp4 : ∀ i, p i = 4 → p (i + 1) = 5 ∨ p (i + 1) = 14 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [5,14] := t; simp at u; exact u
  have sq4 : ∀ i, q i = 4 → q (i + 1) = 5 ∨ q (i + 1) = 14 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [5,14] := t; simp at u; exact u
  have sp5 : ∀ i, p i = 5 → p (i + 1) = 1 ∨ p (i + 1) = 6 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [1,6] := t; simp at u; exact u
  have sq5 : ∀ i, q i = 5 → q (i + 1) = 1 ∨ q (i + 1) = 6 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [1,6] := t; simp at u; exact u
  have sp6 : ∀ i, p i = 6 → p (i + 1) = 7 ∨ p (i + 1) = 16 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [7,16] := t; simp at u; exact u
  have sq6 : ∀ i, q i = 6 → q (i + 1) = 7 ∨ q (i + 1) = 16 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [7,16] := t; simp at u; exact u
  have sp7 : ∀ i, p i = 7 → p (i + 1) = 1 ∨ p (i + 1) = 8 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [1,8] := t; simp at u; exact u
  have sq7 : ∀ i, q i = 7 → q (i + 1) = 1 ∨ q (i + 1) = 8 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [1,8] := t; simp at u; exact u
  have sp8 : ∀ i, p i = 8 → p (i + 1) = 9 ∨ p (i + 1) = 18 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [9,18] := t; simp at u; exact u
  have sq8 : ∀ i, q i = 8 → q (i + 1) = 9 ∨ q (i + 1) = 18 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [9,18] := t; simp at u; exact u
  have sp9 : ∀ i, p i = 9 → p (i + 1) = 0 ∨ p (i + 1) = 1 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [0,1] := t; simp at u; exact u
  have sq9 : ∀ i, q i = 9 → q (i + 1) = 0 ∨ q (i + 1) = 1 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [0,1] := t; simp at u; exact u
  have sp10 : ∀ i, p i = 10 → p (i + 1) = 3 ∨ p (i + 1) = 11 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [3,11] := t; simp at u; exact u
  have sq10 : ∀ i, q i = 10 → q (i + 1) = 3 ∨ q (i + 1) = 11 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [3,11] := t; simp at u; exact u
  have sp11 : ∀ i, p i = 11 → p (i + 1) = 1 ∨ p (i + 1) = 12 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [1,12] := t; simp at u; exact u
  have sq11 : ∀ i, q i = 11 → q (i + 1) = 1 ∨ q (i + 1) = 12 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [1,12] := t; simp at u; exact u
  have sp12 : ∀ i, p i = 12 → p (i + 1) = 4 ∨ p (i + 1) = 13 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [4,13] := t; simp at u; exact u
  have sq12 : ∀ i, q i = 12 → q (i + 1) = 4 ∨ q (i + 1) = 13 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [4,13] := t; simp at u; exact u
  have sp13 : ∀ i, p i = 13 → p (i + 1) = 3 ∨ p (i + 1) = 14 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [3,14] := t; simp at u; exact u
  have sq13 : ∀ i, q i = 13 → q (i + 1) = 3 ∨ q (i + 1) = 14 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [3,14] := t; simp at u; exact u
  have sp14 : ∀ i, p i = 14 → p (i + 1) = 6 ∨ p (i + 1) = 15 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [6,15] := t; simp at u; exact u
  have sq14 : ∀ i, q i = 14 → q (i + 1) = 6 ∨ q (i + 1) = 15 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [6,15] := t; simp at u; exact u
  have sp15 : ∀ i, p i = 15 → p (i + 1) = 5 ∨ p (i + 1) = 16 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [5,16] := t; simp at u; exact u
  have sq15 : ∀ i, q i = 15 → q (i + 1) = 5 ∨ q (i + 1) = 16 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [5,16] := t; simp at u; exact u
  have sp16 : ∀ i, p i = 16 → p (i + 1) = 11 ∨ p (i + 1) = 17 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [11,17] := t; simp at u; exact u
  have sq16 : ∀ i, q i = 16 → q (i + 1) = 11 ∨ q (i + 1) = 17 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [11,17] := t; simp at u; exact u
  have sp17 : ∀ i, p i = 17 → p (i + 1) = 7 ∨ p (i + 1) = 18 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [7,18] := t; simp at u; exact u
  have sq17 : ∀ i, q i = 17 → q (i + 1) = 7 ∨ q (i + 1) = 18 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [7,18] := t; simp at u; exact u
  have sp18 : ∀ i, p i = 18 → p (i + 1) = 11 ∨ p (i + 1) = 19 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [11,19] := t; simp at u; exact u
  have sq18 : ∀ i, q i = 18 → q (i + 1) = 11 ∨ q (i + 1) = 19 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [11,19] := t; simp at u; exact u
  have sp19 : ∀ i, p i = 19 → p (i + 1) = 9 ∨ p (i + 1) = 10 := fun i e => by have t := (hs i).1; rw [e] at t; have u : p (i + 1) ∈ [9,10] := t; simp at u; exact u
  have sq19 : ∀ i, q i = 19 → q (i + 1) = 9 ∨ q (i + 1) = 10 := fun i e => by have t := (hs i).2; rw [e] at t; have u : q (i + 1) ∈ [9,10] := t; simp at u; exact u
  rcases sp11 0 a0 with a1|a1
  · rcases sq14 0 b0 with b1|b1
    ·
      rcases sp1 1 a1 with a2|a2
      · rcases sq6 1 b1 with b2|b2
        ·
          rcases sq7 2 b2 with b3|b3
          · exact hd 1 3 (a1.trans b3.symm)
          · rcases sp2 2 a2 with a3|a3
            ·
              rcases sp3 3 a3 with a4|a4
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sq9 4 b4 with b5|b5
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq0 5 b5 with b6|b6
                      · exact hd 4 6 (a4.trans b6.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · exact hd 6 4 (a6.trans b4.symm)
                      · rcases sq0 5 b5 with b6|b6
                        · exact hd 4 6 (a4.trans b6.symm)
                        · exact hd 6 6 (a6.trans b6.symm)
                  · exact hd 4 5 (a4.trans b5.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq9 4 b4 with b5|b5
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq0 5 b5 with b6|b6
                        · exact hd 1 6 (a1.trans b6.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                    · exact hd 1 5 (a1.trans b5.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq19 5 b5 with b6|b6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
            ·
              rcases sp12 3 a3 with a4|a4
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq9 4 b4 with b5|b5
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq0 5 b5 with b6|b6
                        · exact hd 1 6 (a1.trans b6.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · exact hd 4 8 (a4.trans b8.symm)
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · exact hd 4 8 (a4.trans b8.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                    · exact hd 1 5 (a1.trans b5.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq19 5 b5 with b6|b6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 4 10 (a4.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq10 6 b6 with b7|b7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · exact hd 4 8 (a4.trans b8.symm)
                            · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sp13 4 a4 with a5|a5
                  · rcases sq9 4 b4 with b5|b5
                    ·
                      rcases sq0 5 b5 with b6|b6
                      · exact hd 1 6 (a1.trans b6.symm)
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 1 5 (a1.trans b5.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp13 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sp5 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 1 8 (a1.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 1 (a8.trans b1.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
        ·
          rcases sq16 2 b2 with b3|b3
          · exact hd 0 3 (a0.trans b3.symm)
          · rcases sp2 2 a2 with a3|a3
            ·
              rcases sq17 3 b3 with b4|b4
              · rcases sp3 3 a3 with a4|a4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sp2 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 8 (a9.trans b8.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 3 11 (a3.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 4 10 (a4.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    · exact hd 1 5 (a1.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 3 11 (a3.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
              · rcases sp3 3 a3 with a4|a4
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq19 5 b5 with b6|b6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
            ·
              rcases sp12 3 a3 with a4|a4
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    · exact hd 1 5 (a1.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 4 10 (a4.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sp5 10 a10 with a11|a11
                                          · rcases sq10 10 b10 with b11|b11
                                            ·
                                              rcases sq3 11 b11 with b12|b12
                                              · exact hd 11 12 (a11.trans b12.symm)
                                              · exact hd 9 12 (a9.trans b12.symm)
                                            · exact hd 0 11 (a0.trans b11.symm)
                                          · exact hd 11 1 (a11.trans b1.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 4 10 (a4.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq19 5 b5 with b6|b6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 4 10 (a4.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq10 6 b6 with b7|b7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · exact hd 4 8 (a4.trans b8.symm)
                            · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sp13 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    · exact hd 1 5 (a1.trans b5.symm)
                    ·
                      rcases sp3 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 5 11 (a5.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sp5 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 1 8 (a1.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 1 (a8.trans b1.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq18 6 b6 with b7|b7
                            · exact hd 0 7 (a0.trans b7.symm)
                            ·
                              rcases sp5 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sp1 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · rcases sp2 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 5 11 (a5.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 9 7 (a9.trans b7.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 1 (a8.trans b1.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp13 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sp5 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 1 8 (a1.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 1 (a8.trans b1.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
      · rcases sq6 1 b1 with b2|b2
        ·
          rcases sq7 2 b2 with b3|b3
          · exact hd 1 3 (a1.trans b3.symm)
          · rcases sp19 2 a2 with a3|a3
            ·
              rcases sq8 3 b3 with b4|b4
              · exact hd 3 4 (a3.trans b4.symm)
              · rcases sp9 3 a3 with a4|a4
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
            ·
              rcases sp10 3 a3 with a4|a4
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sq9 4 b4 with b5|b5
                  · rcases sp3 4 a4 with a5|a5
                    ·
                      rcases sq0 5 b5 with b6|b6
                      · exact hd 5 6 (a5.trans b6.symm)
                      · exact hd 3 6 (a3.trans b6.symm)
                    ·
                      rcases sq0 5 b5 with b6|b6
                      · exact hd 1 6 (a1.trans b6.symm)
                      · exact hd 3 6 (a3.trans b6.symm)
                  · exact hd 1 5 (a1.trans b5.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sq9 4 b4 with b5|b5
                  · rcases sp11 4 a4 with a5|a5
                    ·
                      rcases sq0 5 b5 with b6|b6
                      · exact hd 5 6 (a5.trans b6.symm)
                      · exact hd 3 6 (a3.trans b6.symm)
                    ·
                      rcases sq0 5 b5 with b6|b6
                      · exact hd 1 6 (a1.trans b6.symm)
                      · exact hd 3 6 (a3.trans b6.symm)
                  · exact hd 1 5 (a1.trans b5.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
        ·
          rcases sq16 2 b2 with b3|b3
          · exact hd 0 3 (a0.trans b3.symm)
          · rcases sp19 2 a2 with a3|a3
            ·
              rcases sq17 3 b3 with b4|b4
              · rcases sp9 3 a3 with a4|a4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp0 4 a4 with a5|a5
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp10 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp19 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
              · rcases sp9 3 a3 with a4|a4
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
            ·
              rcases sp10 3 a3 with a4|a4
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp3 4 a4 with a5|a5
                    ·
                      rcases sp1 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp19 6 a6 with a7|a7
                          · exact hd 7 6 (a7.trans b6.symm)
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp4 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp5 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 1 (a7.trans b1.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · exact hd 6 0 (a6.trans b0.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp11 4 a4 with a5|a5
                    ·
                      rcases sp1 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp19 6 a6 with a7|a7
                          · exact hd 7 6 (a7.trans b6.symm)
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp12 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp13 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
    ·
      rcases sq15 1 b1 with b2|b2
      · rcases sp1 1 a1 with a2|a2
        ·
          rcases sq5 2 b2 with b3|b3
          · exact hd 1 3 (a1.trans b3.symm)
          · rcases sp2 2 a2 with a3|a3
            ·
              rcases sp3 3 a3 with a4|a4
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sp2 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 8 (a9.trans b8.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sq16 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq17 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq19 9 b9 with b10|b10
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sp1 10 a10 with a11|a11
                                          · rcases sq9 10 b10 with b11|b11
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 10 12 (a10.trans b12.symm)
                                              · rcases sp2 11 a11 with a12|a12
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 12 13 (a12.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 9 13 (a9.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                            · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 11 9 (a11.trans b9.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                    ·
                                      rcases sp12 9 a9 with a10|a10
                                      · rcases sq19 9 b9 with b10|b10
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                      · rcases sq19 9 b9 with b10|b10
                                        ·
                                          rcases sp13 10 a10 with a11|a11
                                          · rcases sq9 10 b10 with b11|b11
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 7 12 (a7.trans b12.symm)
                                              · rcases sp3 11 a11 with a12|a12
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 11 13 (a11.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                                ·
                                                  rcases sp4 12 a12 with a13|a13
                                                  · exact hd 13 2 (a13.trans b2.symm)
                                                  · exact hd 13 0 (a13.trans b0.symm)
                                            · exact hd 7 11 (a7.trans b11.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 8 (a9.trans b8.symm)
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · rcases sp1 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq19 9 b9 with b10|b10
                                        ·
                                          rcases sq9 10 b10 with b11|b11
                                          · rcases sp2 10 a10 with a11|a11
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 9 12 (a9.trans b12.symm)
                                              · rcases sp3 11 a11 with a12|a12
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 11 13 (a11.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                                ·
                                                  rcases sp4 12 a12 with a13|a13
                                                  · exact hd 13 2 (a13.trans b2.symm)
                                                  · exact hd 13 0 (a13.trans b0.symm)
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 9 12 (a9.trans b12.symm)
                                              · rcases sp12 11 a11 with a12|a12
                                                ·
                                                  rcases sp4 12 a12 with a13|a13
                                                  · exact hd 13 2 (a13.trans b2.symm)
                                                  · exact hd 13 0 (a13.trans b0.symm)
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 8 13 (a8.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                          · exact hd 9 11 (a9.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 9 (a10.trans b9.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp9 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp0 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sp3 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp1 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                            ·
                              rcases sp11 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp1 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 7 9 (a7.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 4 10 (a4.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 7 9 (a7.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · exact hd 5 2 (a5.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · exact hd 5 2 (a5.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
            ·
              rcases sp12 3 a3 with a4|a4
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · exact hd 5 2 (a5.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · exact hd 5 2 (a5.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sp13 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    · exact hd 1 5 (a1.trans b5.symm)
                    ·
                      rcases sp3 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · exact hd 7 2 (a7.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · exact hd 7 2 (a7.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp13 4 a4 with a5|a5
                  · rcases sq16 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sq17 5 b5 with b6|b6
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sp2 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · rcases sp1 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq19 9 b9 with b10|b10
                                        ·
                                          rcases sq9 10 b10 with b11|b11
                                          · rcases sp2 10 a10 with a11|a11
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 9 12 (a9.trans b12.symm)
                                              · rcases sp3 11 a11 with a12|a12
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 11 13 (a11.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                                ·
                                                  rcases sp4 12 a12 with a13|a13
                                                  · exact hd 13 2 (a13.trans b2.symm)
                                                  · exact hd 13 0 (a13.trans b0.symm)
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 9 12 (a9.trans b12.symm)
                                              · rcases sp12 11 a11 with a12|a12
                                                ·
                                                  rcases sp4 12 a12 with a13|a13
                                                  · exact hd 13 2 (a13.trans b2.symm)
                                                  · exact hd 13 0 (a13.trans b0.symm)
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 8 13 (a8.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                          · exact hd 9 11 (a9.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 9 (a10.trans b9.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq19 9 b9 with b10|b10
                                        ·
                                          rcases sq9 10 b10 with b11|b11
                                          · rcases sp3 10 a10 with a11|a11
                                            ·
                                              rcases sp1 11 a11 with a12|a12
                                              · rcases sq0 11 b11 with b12|b12
                                                · exact hd 11 12 (a11.trans b12.symm)
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 10 13 (a10.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                              · exact hd 12 9 (a12.trans b9.symm)
                                            ·
                                              rcases sp4 11 a11 with a12|a12
                                              · exact hd 12 2 (a12.trans b2.symm)
                                              · exact hd 12 0 (a12.trans b0.symm)
                                          · exact hd 6 11 (a6.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                · exact hd 8 8 (a8.trans b8.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp10 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 8 10 (a8.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 8 10 (a8.trans b10.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · exact hd 7 2 (a7.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · exact hd 7 2 (a7.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
        ·
          rcases sq5 2 b2 with b3|b3
          · exact hd 1 3 (a1.trans b3.symm)
          · rcases sp19 2 a2 with a3|a3
            ·
              rcases sp9 3 a3 with a4|a4
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp0 4 a4 with a5|a5
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp10 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                ·
                  rcases sq16 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp0 4 a4 with a5|a5
                    ·
                      rcases sq17 5 b5 with b6|b6
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp3 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp12 7 a7 with a8|a8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · rcases sp19 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp9 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp10 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp10 5 a5 with a6|a6
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 1 7 (a1.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 1 7 (a1.trans b7.symm)
                          · rcases sp11 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp12 7 a7 with a8|a8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp19 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sq16 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq17 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                · exact hd 3 8 (a3.trans b8.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp9 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp0 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp3 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 3 8 (a3.trans b8.symm)
                              · rcases sp11 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 7 9 (a7.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 7 9 (a7.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
            ·
              rcases sp10 3 a3 with a4|a4
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp3 4 a4 with a5|a5
                    ·
                      rcases sp1 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp19 6 a6 with a7|a7
                          · exact hd 7 6 (a7.trans b6.symm)
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp4 5 a5 with a6|a6
                      · exact hd 6 2 (a6.trans b2.symm)
                      · exact hd 6 0 (a6.trans b0.symm)
                ·
                  rcases sq16 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp3 4 a4 with a5|a5
                    ·
                      rcases sq17 5 b5 with b6|b6
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sp3 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp1 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 3 10 (a3.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 3 10 (a3.trans b10.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                            ·
                              rcases sp12 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp13 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 5 10 (a5.trans b10.symm)
                                      · exact hd 3 10 (a3.trans b10.symm)
                                    · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · rcases sp19 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp9 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                            ·
                              rcases sp10 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp11 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 5 10 (a5.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp4 5 a5 with a6|a6
                      · exact hd 6 2 (a6.trans b2.symm)
                      · exact hd 6 0 (a6.trans b0.symm)
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp11 4 a4 with a5|a5
                    ·
                      rcases sp1 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp19 6 a6 with a7|a7
                          · exact hd 7 6 (a7.trans b6.symm)
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp12 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · exact hd 7 2 (a7.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · exact hd 7 2 (a7.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp13 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                ·
                  rcases sq16 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp11 4 a4 with a5|a5
                    ·
                      rcases sq17 5 b5 with b6|b6
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sp3 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp1 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 3 10 (a3.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 3 10 (a3.trans b10.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                            ·
                              rcases sp12 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp13 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 5 10 (a5.trans b10.symm)
                                      · exact hd 3 10 (a3.trans b10.symm)
                                    · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · rcases sp19 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp9 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                            ·
                              rcases sp10 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp11 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 5 10 (a5.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp12 5 a5 with a6|a6
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · exact hd 7 2 (a7.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · exact hd 7 2 (a7.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sp13 6 a6 with a7|a7
                          · rcases sq7 6 b6 with b7|b7
                            · exact hd 1 7 (a1.trans b7.symm)
                            ·
                              rcases sp3 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp1 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 3 10 (a3.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 3 10 (a3.trans b10.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 2 9 (a2.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
      · rcases sp1 1 a1 with a2|a2
        ·
          rcases sq16 2 b2 with b3|b3
          · exact hd 0 3 (a0.trans b3.symm)
          · rcases sp2 2 a2 with a3|a3
            ·
              rcases sq17 3 b3 with b4|b4
              · rcases sp3 3 a3 with a4|a4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sp2 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 8 (a9.trans b8.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp6 9 a9 with a10|a10
                                      · exact hd 10 4 (a10.trans b4.symm)
                                      · exact hd 10 2 (a10.trans b2.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 3 11 (a3.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp6 9 a9 with a10|a10
                                      · exact hd 10 4 (a10.trans b4.symm)
                                      · exact hd 10 2 (a10.trans b2.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 4 10 (a4.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    · exact hd 1 5 (a1.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 3 11 (a3.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · exact hd 7 4 (a7.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · exact hd 7 4 (a7.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
              · rcases sp3 3 a3 with a4|a4
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp5 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · rcases sp7 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp8 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 4 (a9.trans b4.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                      · rcases sp5 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
            ·
              rcases sp12 3 a3 with a4|a4
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    · exact hd 1 5 (a1.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 4 10 (a4.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · rcases sp5 10 a10 with a11|a11
                                            ·
                                              rcases sq3 11 b11 with b12|b12
                                              · exact hd 11 12 (a11.trans b12.symm)
                                              · exact hd 9 12 (a9.trans b12.symm)
                                            ·
                                              rcases sp6 11 a11 with a12|a12
                                              · exact hd 12 4 (a12.trans b4.symm)
                                              · exact hd 12 2 (a12.trans b2.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 4 10 (a4.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · exact hd 7 4 (a7.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · exact hd 7 4 (a7.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp5 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 4 10 (a4.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · rcases sp7 7 a7 with a8|a8
                                ·
                                  rcases sp1 8 a8 with a9|a9
                                  · rcases sq10 8 b8 with b9|b9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 4 10 (a4.trans b10.symm)
                                    · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 9 5 (a9.trans b5.symm)
                                ·
                                  rcases sp8 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 4 (a9.trans b4.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                      · rcases sp5 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq10 6 b6 with b7|b7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · exact hd 4 8 (a4.trans b8.symm)
                            · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · rcases sq10 6 b6 with b7|b7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · exact hd 4 8 (a4.trans b8.symm)
                            · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sp13 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    · exact hd 1 5 (a1.trans b5.symm)
                    ·
                      rcases sp3 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 5 11 (a5.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · rcases sp5 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp6 8 a8 with a9|a9
                                  · exact hd 9 4 (a9.trans b4.symm)
                                  · exact hd 9 2 (a9.trans b2.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq18 6 b6 with b7|b7
                            · exact hd 0 7 (a0.trans b7.symm)
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp5 7 a7 with a8|a8
                                ·
                                  rcases sp1 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · rcases sp2 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 5 11 (a5.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 9 7 (a9.trans b7.symm)
                                ·
                                  rcases sp6 8 a8 with a9|a9
                                  · exact hd 9 4 (a9.trans b4.symm)
                                  · exact hd 9 2 (a9.trans b2.symm)
                              · rcases sp5 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp6 8 a8 with a9|a9
                                  · exact hd 9 4 (a9.trans b4.symm)
                                  · exact hd 9 2 (a9.trans b2.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp13 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · rcases sp5 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 5 9 (a5.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                      · rcases sp3 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 5 7 (a5.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
        ·
          rcases sq16 2 b2 with b3|b3
          · exact hd 0 3 (a0.trans b3.symm)
          · rcases sp19 2 a2 with a3|a3
            ·
              rcases sq17 3 b3 with b4|b4
              · rcases sp9 3 a3 with a4|a4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp0 4 a4 with a5|a5
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp1 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp10 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                    ·
                      rcases sq8 5 b5 with b6|b6
                      · exact hd 3 6 (a3.trans b6.symm)
                      · rcases sp19 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
              · rcases sp9 3 a3 with a4|a4
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
            ·
              rcases sp10 3 a3 with a4|a4
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp3 4 a4 with a5|a5
                    ·
                      rcases sp1 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp19 6 a6 with a7|a7
                          · exact hd 7 6 (a7.trans b6.symm)
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp4 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp5 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            ·
                              rcases sp6 7 a7 with a8|a8
                              · exact hd 8 4 (a8.trans b4.symm)
                              · exact hd 8 2 (a8.trans b2.symm)
                          · exact hd 1 7 (a1.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · exact hd 6 0 (a6.trans b0.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 1 5 (a1.trans b5.symm)
                  · rcases sp11 4 a4 with a5|a5
                    ·
                      rcases sp1 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp2 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp19 6 a6 with a7|a7
                          · exact hd 7 6 (a7.trans b6.symm)
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 5 8 (a5.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            · exact hd 5 7 (a5.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                    ·
                      rcases sp12 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp4 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp13 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 1 8 (a1.trans b8.symm)
                              · exact hd 3 8 (a3.trans b8.symm)
                            · exact hd 1 7 (a1.trans b7.symm)
                          · exact hd 7 0 (a7.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · exact hd 2 7 (a2.trans b7.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · exact hd 2 5 (a2.trans b5.symm)
  · rcases sq14 0 b0 with b1|b1
    ·
      rcases sp12 1 a1 with a2|a2
      · rcases sq6 1 b1 with b2|b2
        ·
          rcases sp4 2 a2 with a3|a3
          · rcases sq7 2 b2 with b3|b3
            ·
              rcases sp5 3 a3 with a4|a4
              · exact hd 4 3 (a4.trans b3.symm)
              · exact hd 4 1 (a4.trans b1.symm)
            ·
              rcases sp5 3 a3 with a4|a4
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sq9 4 b4 with b5|b5
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq0 5 b5 with b6|b6
                      · exact hd 4 6 (a4.trans b6.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 2 8 (a2.trans b8.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · exact hd 6 4 (a6.trans b4.symm)
                      · rcases sq0 5 b5 with b6|b6
                        · exact hd 4 6 (a4.trans b6.symm)
                        · exact hd 6 6 (a6.trans b6.symm)
                  · exact hd 4 5 (a4.trans b5.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq10 8 b8 with b9|b9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 2 8 (a2.trans b8.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
              · exact hd 4 1 (a4.trans b1.symm)
          · exact hd 3 0 (a3.trans b0.symm)
        ·
          rcases sp4 2 a2 with a3|a3
          · rcases sq16 2 b2 with b3|b3
            · exact hd 0 3 (a0.trans b3.symm)
            ·
              rcases sp5 3 a3 with a4|a4
              · rcases sq17 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sp2 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 8 (a9.trans b8.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq10 8 b8 with b9|b9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · rcases sp2 10 a10 with a11|a11
                                            · exact hd 11 11 (a11.trans b11.symm)
                                            ·
                                              rcases sq3 11 b11 with b12|b12
                                              · exact hd 9 12 (a9.trans b12.symm)
                                              · exact hd 7 12 (a7.trans b12.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq10 8 b8 with b9|b9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 4 10 (a4.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq10 8 b8 with b9|b9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 2 8 (a2.trans b8.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
              · exact hd 4 1 (a4.trans b1.symm)
          · exact hd 3 0 (a3.trans b0.symm)
      · rcases sq6 1 b1 with b2|b2
        ·
          rcases sp13 2 a2 with a3|a3
          · rcases sq7 2 b2 with b3|b3
            ·
              rcases sp3 3 a3 with a4|a4
              · exact hd 4 3 (a4.trans b3.symm)
              · rcases sq1 3 b3 with b4|b4
                ·
                  rcases sq2 4 b4 with b5|b5
                  · exact hd 3 5 (a3.trans b5.symm)
                  · exact hd 1 5 (a1.trans b5.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq19 4 b4 with b5|b5
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · exact hd 6 3 (a6.trans b3.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · exact hd 6 3 (a6.trans b3.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
            ·
              rcases sp3 3 a3 with a4|a4
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sq9 4 b4 with b5|b5
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq0 5 b5 with b6|b6
                      · exact hd 4 6 (a4.trans b6.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · exact hd 6 4 (a6.trans b4.symm)
                      · rcases sq0 5 b5 with b6|b6
                        · exact hd 4 6 (a4.trans b6.symm)
                        · exact hd 6 6 (a6.trans b6.symm)
                  · exact hd 4 5 (a4.trans b5.symm)
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
              · rcases sq8 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq9 4 b4 with b5|b5
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq0 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · exact hd 6 5 (a6.trans b5.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq19 5 b5 with b6|b6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
          · exact hd 3 0 (a3.trans b0.symm)
        ·
          rcases sp13 2 a2 with a3|a3
          · rcases sq16 2 b2 with b3|b3
            · exact hd 0 3 (a0.trans b3.symm)
            ·
              rcases sq17 3 b3 with b4|b4
              · rcases sp3 3 a3 with a4|a4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sp2 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 8 (a9.trans b8.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sp5 8 a8 with a9|a9
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 3 11 (a3.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    · exact hd 4 9 (a4.trans b9.symm)
                                  · exact hd 9 1 (a9.trans b1.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 4 10 (a4.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · exact hd 6 5 (a6.trans b5.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 3 11 (a3.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
              · rcases sp3 3 a3 with a4|a4
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq19 5 b5 with b6|b6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                      · exact hd 6 1 (a6.trans b1.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
          · exact hd 3 0 (a3.trans b0.symm)
    ·
      rcases sp12 1 a1 with a2|a2
      · rcases sq15 1 b1 with b2|b2
        ·
          rcases sp4 2 a2 with a3|a3
          · exact hd 3 2 (a3.trans b2.symm)
          · exact hd 3 0 (a3.trans b0.symm)
        ·
          rcases sp4 2 a2 with a3|a3
          · rcases sq16 2 b2 with b3|b3
            · exact hd 0 3 (a0.trans b3.symm)
            ·
              rcases sq17 3 b3 with b4|b4
              · rcases sp5 3 a3 with a4|a4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sp2 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 8 (a9.trans b8.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp6 9 a9 with a10|a10
                                      · exact hd 10 4 (a10.trans b4.symm)
                                      · exact hd 10 2 (a10.trans b2.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    ·
                                      rcases sp6 9 a9 with a10|a10
                                      · exact hd 10 4 (a10.trans b4.symm)
                                      · exact hd 10 2 (a10.trans b2.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · rcases sp2 10 a10 with a11|a11
                                            · exact hd 11 11 (a11.trans b11.symm)
                                            ·
                                              rcases sq3 11 b11 with b12|b12
                                              · exact hd 9 12 (a9.trans b12.symm)
                                              · exact hd 7 12 (a7.trans b12.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp6 9 a9 with a10|a10
                                      · exact hd 10 4 (a10.trans b4.symm)
                                      · exact hd 10 2 (a10.trans b2.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    ·
                                      rcases sp6 9 a9 with a10|a10
                                      · exact hd 10 4 (a10.trans b4.symm)
                                      · exact hd 10 2 (a10.trans b2.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 4 10 (a4.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sp6 4 a4 with a5|a5
                  · exact hd 5 4 (a5.trans b4.symm)
                  · exact hd 5 2 (a5.trans b2.symm)
              · rcases sp5 3 a3 with a4|a4
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 4 10 (a4.trans b10.symm)
                                      · exact hd 7 10 (a7.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 7 8 (a7.trans b8.symm)
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 2 8 (a2.trans b8.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
                ·
                  rcases sp6 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp7 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    ·
                                      rcases sq3 9 b9 with b10|b10
                                      · exact hd 6 10 (a6.trans b10.symm)
                                      · exact hd 2 10 (a2.trans b10.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp8 6 a6 with a7|a7
                          · exact hd 7 6 (a7.trans b6.symm)
                          · exact hd 7 4 (a7.trans b4.symm)
                      · rcases sp7 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq10 6 b6 with b7|b7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · exact hd 2 8 (a2.trans b8.symm)
                            · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp8 6 a6 with a7|a7
                          · rcases sq10 6 b6 with b7|b7
                            ·
                              rcases sq3 7 b7 with b8|b8
                              · rcases sp9 7 a7 with a8|a8
                                ·
                                  rcases sp0 8 a8 with a9|a9
                                  · exact hd 9 8 (a9.trans b8.symm)
                                  · exact hd 9 6 (a9.trans b6.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                              · exact hd 2 8 (a2.trans b8.symm)
                            · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 7 4 (a7.trans b4.symm)
                  · exact hd 5 2 (a5.trans b2.symm)
          · exact hd 3 0 (a3.trans b0.symm)
      · rcases sq15 1 b1 with b2|b2
        ·
          rcases sp13 2 a2 with a3|a3
          · rcases sq5 2 b2 with b3|b3
            ·
              rcases sp3 3 a3 with a4|a4
              · exact hd 4 3 (a4.trans b3.symm)
              · rcases sq1 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · exact hd 5 2 (a5.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · exact hd 5 2 (a5.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
            ·
              rcases sp3 3 a3 with a4|a4
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sp2 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 8 (a9.trans b8.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sq16 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq17 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq19 9 b9 with b10|b10
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sp1 10 a10 with a11|a11
                                          · rcases sq9 10 b10 with b11|b11
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 10 12 (a10.trans b12.symm)
                                              · rcases sp2 11 a11 with a12|a12
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 12 13 (a12.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 9 13 (a9.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                            · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 11 9 (a11.trans b9.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                    ·
                                      rcases sp12 9 a9 with a10|a10
                                      · rcases sq19 9 b9 with b10|b10
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                      · rcases sq19 9 b9 with b10|b10
                                        ·
                                          rcases sp13 10 a10 with a11|a11
                                          · rcases sq9 10 b10 with b11|b11
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 7 12 (a7.trans b12.symm)
                                              · rcases sp3 11 a11 with a12|a12
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 11 13 (a11.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                                ·
                                                  rcases sp4 12 a12 with a13|a13
                                                  · exact hd 13 2 (a13.trans b2.symm)
                                                  · exact hd 13 0 (a13.trans b0.symm)
                                            · exact hd 7 11 (a7.trans b11.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 8 (a9.trans b8.symm)
                                  · rcases sq9 8 b8 with b9|b9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · exact hd 9 10 (a9.trans b10.symm)
                                    · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 9 10 (a9.trans b10.symm)
                                      · rcases sp1 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq19 9 b9 with b10|b10
                                        ·
                                          rcases sq9 10 b10 with b11|b11
                                          · rcases sp2 10 a10 with a11|a11
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 9 12 (a9.trans b12.symm)
                                              · rcases sp3 11 a11 with a12|a12
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 11 13 (a11.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                                ·
                                                  rcases sp4 12 a12 with a13|a13
                                                  · exact hd 13 2 (a13.trans b2.symm)
                                                  · exact hd 13 0 (a13.trans b0.symm)
                                            ·
                                              rcases sq0 11 b11 with b12|b12
                                              · exact hd 9 12 (a9.trans b12.symm)
                                              · rcases sp12 11 a11 with a12|a12
                                                ·
                                                  rcases sp4 12 a12 with a13|a13
                                                  · exact hd 13 2 (a13.trans b2.symm)
                                                  · exact hd 13 0 (a13.trans b0.symm)
                                                ·
                                                  rcases sq10 12 b12 with b13|b13
                                                  · exact hd 8 13 (a8.trans b13.symm)
                                                  · exact hd 0 13 (a0.trans b13.symm)
                                          · exact hd 9 11 (a9.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 9 (a10.trans b9.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sp4 10 a10 with a11|a11
                                          · exact hd 11 2 (a11.trans b2.symm)
                                          · exact hd 11 0 (a11.trans b0.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · exact hd 8 2 (a8.trans b2.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp9 6 a6 with a7|a7
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp0 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                            ·
                              rcases sq8 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq17 5 b5 with b6|b6
                        ·
                          rcases sq7 6 b6 with b7|b7
                          · exact hd 4 7 (a4.trans b7.symm)
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sp3 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp1 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 0 9 (a0.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                                ·
                                  rcases sp4 8 a8 with a9|a9
                                  · exact hd 9 2 (a9.trans b2.symm)
                                  · exact hd 9 0 (a9.trans b0.symm)
                            ·
                              rcases sp11 7 a7 with a8|a8
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp1 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 8 10 (a8.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                  · exact hd 8 9 (a8.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 7 9 (a7.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                              · rcases sq8 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · exact hd 10 2 (a10.trans b2.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 4 10 (a4.trans b10.symm)
                                      · exact hd 6 10 (a6.trans b10.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq18 8 b8 with b9|b9
                                  · exact hd 7 9 (a7.trans b9.symm)
                                  · exact hd 5 9 (a5.trans b9.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
              · rcases sq6 3 b3 with b4|b4
                ·
                  rcases sp4 4 a4 with a5|a5
                  · exact hd 5 2 (a5.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · exact hd 5 2 (a5.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
          · exact hd 3 0 (a3.trans b0.symm)
        ·
          rcases sp13 2 a2 with a3|a3
          · rcases sq16 2 b2 with b3|b3
            · exact hd 0 3 (a0.trans b3.symm)
            ·
              rcases sq17 3 b3 with b4|b4
              · rcases sp3 3 a3 with a4|a4
                ·
                  rcases sq7 4 b4 with b5|b5
                  · exact hd 4 5 (a4.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sp2 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 7 8 (a7.trans b8.symm)
                              · rcases sp1 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sp19 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 8 (a9.trans b8.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp2 8 a8 with a9|a9
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp3 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 9 11 (a9.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                    ·
                                      rcases sq0 9 b9 with b10|b10
                                      · exact hd 7 10 (a7.trans b10.symm)
                                      · rcases sp12 9 a9 with a10|a10
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                  · exact hd 7 9 (a7.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 7 (a8.trans b7.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 6 11 (a6.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp6 9 a9 with a10|a10
                                      · exact hd 10 4 (a10.trans b4.symm)
                                      · exact hd 10 2 (a10.trans b2.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp5 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 3 11 (a3.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp6 9 a9 with a10|a10
                                      · exact hd 10 4 (a10.trans b4.symm)
                                      · exact hd 10 2 (a10.trans b2.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq19 7 b7 with b8|b8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 4 10 (a4.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 4 9 (a4.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                    ·
                      rcases sp19 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        · exact hd 6 6 (a6.trans b6.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp10 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 4 8 (a4.trans b8.symm)
                              · exact hd 6 8 (a6.trans b8.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · exact hd 5 7 (a5.trans b7.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq7 4 b4 with b5|b5
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · exact hd 6 5 (a6.trans b5.symm)
                      · rcases sq1 5 b5 with b6|b6
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · exact hd 7 4 (a7.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · exact hd 7 4 (a7.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                    ·
                      rcases sp5 5 a5 with a6|a6
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            ·
                              rcases sp19 7 a7 with a8|a8
                              · exact hd 8 6 (a8.trans b6.symm)
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 6 8 (a6.trans b8.symm)
                                · exact hd 8 8 (a8.trans b8.symm)
                          · exact hd 6 7 (a6.trans b7.symm)
                        ·
                          rcases sq18 6 b6 with b7|b7
                          · exact hd 0 7 (a0.trans b7.symm)
                          · rcases sp1 6 a6 with a7|a7
                            ·
                              rcases sq19 7 b7 with b8|b8
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp3 8 a8 with a9|a9
                                    ·
                                      rcases sp1 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 9 10 (a9.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 7 (a10.trans b7.symm)
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 8 11 (a8.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                                ·
                                  rcases sq9 8 b8 with b9|b9
                                  · rcases sp12 8 a8 with a9|a9
                                    ·
                                      rcases sp4 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 3 11 (a3.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                    ·
                                      rcases sp13 9 a9 with a10|a10
                                      · rcases sq0 9 b9 with b10|b10
                                        · exact hd 6 10 (a6.trans b10.symm)
                                        ·
                                          rcases sq10 10 b10 with b11|b11
                                          · exact hd 10 11 (a10.trans b11.symm)
                                          · exact hd 0 11 (a0.trans b11.symm)
                                      · exact hd 10 0 (a10.trans b0.symm)
                                  · exact hd 6 9 (a6.trans b9.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 7 7 (a7.trans b7.symm)
                      · rcases sq8 5 b5 with b6|b6
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · exact hd 7 4 (a7.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · exact hd 7 4 (a7.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
              · rcases sp3 3 a3 with a4|a4
                ·
                  rcases sq18 4 b4 with b5|b5
                  · exact hd 0 5 (a0.trans b5.symm)
                  · rcases sp1 4 a4 with a5|a5
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp3 6 a6 with a7|a7
                            ·
                              rcases sp1 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 7 8 (a7.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 5 (a8.trans b5.symm)
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 6 9 (a6.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                        ·
                          rcases sq9 6 b6 with b7|b7
                          · rcases sp12 6 a6 with a7|a7
                            ·
                              rcases sp4 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                            ·
                              rcases sp13 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 4 8 (a4.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · exact hd 8 0 (a8.trans b0.symm)
                          · exact hd 4 7 (a4.trans b7.symm)
                      · rcases sp2 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                    · exact hd 5 5 (a5.trans b5.symm)
                ·
                  rcases sp4 4 a4 with a5|a5
                  · rcases sq18 4 b4 with b5|b5
                    · exact hd 0 5 (a0.trans b5.symm)
                    ·
                      rcases sq19 5 b5 with b6|b6
                      · rcases sp5 5 a5 with a6|a6
                        ·
                          rcases sp1 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sq0 7 b7 with b8|b8
                              · exact hd 6 8 (a6.trans b8.symm)
                              · rcases sp2 7 a7 with a8|a8
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 8 9 (a8.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                            · exact hd 6 7 (a6.trans b7.symm)
                          · exact hd 7 5 (a7.trans b5.symm)
                        ·
                          rcases sp6 6 a6 with a7|a7
                          · rcases sq9 6 b6 with b7|b7
                            ·
                              rcases sp7 7 a7 with a8|a8
                              · rcases sq0 7 b7 with b8|b8
                                · exact hd 8 8 (a8.trans b8.symm)
                                ·
                                  rcases sq10 8 b8 with b9|b9
                                  · exact hd 3 9 (a3.trans b9.symm)
                                  · exact hd 0 9 (a0.trans b9.symm)
                              · rcases sq0 7 b7 with b8|b8
                                ·
                                  rcases sp8 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 4 (a9.trans b4.symm)
                                ·
                                  rcases sp8 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 4 (a9.trans b4.symm)
                            ·
                              rcases sp7 7 a7 with a8|a8
                              · exact hd 8 7 (a8.trans b7.symm)
                              · rcases sq1 7 b7 with b8|b8
                                ·
                                  rcases sp8 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 4 (a9.trans b4.symm)
                                ·
                                  rcases sp8 8 a8 with a9|a9
                                  · exact hd 9 6 (a9.trans b6.symm)
                                  · exact hd 9 4 (a9.trans b4.symm)
                          · exact hd 7 2 (a7.trans b2.symm)
                      · rcases sp5 5 a5 with a6|a6
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                        ·
                          rcases sq10 6 b6 with b7|b7
                          · exact hd 3 7 (a3.trans b7.symm)
                          · exact hd 0 7 (a0.trans b7.symm)
                  · exact hd 5 0 (a5.trans b0.symm)
          · exact hd 3 0 (a3.trans b0.symm)
