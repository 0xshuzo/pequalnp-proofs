import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27303

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27303

open PEqualNP.Outside.L_lib_27303 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27303 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 19), (0, 23), (1, 10), (1, 12), (1, 19), (1, 24), (2, 6), (2, 11), (2, 16), (3, 11), (3, 14), (3, 21), (3, 26), (4, 15), (4, 16), (4, 26), (5, 9), (5, 13), (5, 18), (6, 12), (6, 22), (6, 23), (7, 11), (7, 15), (7, 20), (8, 11), (8, 15), (8, 26), (9, 13), (9, 17), (9, 25), (10, 19), (10, 23), (10, 24), (12, 20), (12, 24), (13, 14), (13, 18), (13, 25), (14, 17), (15, 22), (16, 22), (16, 25), (17, 21), (18, 21), (19, 20), (20, 22), (21, 25), (23, 24)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 9 ≠ col 13 := h (9, 13) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 9 = 0 ∧ c 13 = 1 :=
    ⟨fun v => sg (col 9) (col 13) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 2 := hc (0, 2) (by decide)
  have h1 : c 0 ≠ c 7 := hc (0, 7) (by decide)
  have h2 : c 0 ≠ c 19 := hc (0, 19) (by decide)
  have h3 : c 0 ≠ c 23 := hc (0, 23) (by decide)
  have h4 : c 1 ≠ c 10 := hc (1, 10) (by decide)
  have h5 : c 1 ≠ c 12 := hc (1, 12) (by decide)
  have h6 : c 1 ≠ c 19 := hc (1, 19) (by decide)
  have h7 : c 1 ≠ c 24 := hc (1, 24) (by decide)
  have h8 : c 2 ≠ c 6 := hc (2, 6) (by decide)
  have h9 : c 2 ≠ c 11 := hc (2, 11) (by decide)
  have h10 : c 2 ≠ c 16 := hc (2, 16) (by decide)
  have h11 : c 3 ≠ c 11 := hc (3, 11) (by decide)
  have h12 : c 3 ≠ c 14 := hc (3, 14) (by decide)
  have h13 : c 3 ≠ c 21 := hc (3, 21) (by decide)
  have h14 : c 3 ≠ c 26 := hc (3, 26) (by decide)
  have h15 : c 4 ≠ c 15 := hc (4, 15) (by decide)
  have h16 : c 4 ≠ c 16 := hc (4, 16) (by decide)
  have h17 : c 4 ≠ c 26 := hc (4, 26) (by decide)
  have h18 : c 5 ≠ c 9 := hc (5, 9) (by decide)
  have h19 : c 5 ≠ c 13 := hc (5, 13) (by decide)
  have h20 : c 5 ≠ c 18 := hc (5, 18) (by decide)
  have h21 : c 6 ≠ c 12 := hc (6, 12) (by decide)
  have h22 : c 6 ≠ c 22 := hc (6, 22) (by decide)
  have h23 : c 6 ≠ c 23 := hc (6, 23) (by decide)
  have h24 : c 7 ≠ c 11 := hc (7, 11) (by decide)
  have h25 : c 7 ≠ c 15 := hc (7, 15) (by decide)
  have h26 : c 7 ≠ c 20 := hc (7, 20) (by decide)
  have h27 : c 8 ≠ c 11 := hc (8, 11) (by decide)
  have h28 : c 8 ≠ c 15 := hc (8, 15) (by decide)
  have h29 : c 8 ≠ c 26 := hc (8, 26) (by decide)
  have h30 : c 9 ≠ c 13 := hc (9, 13) (by decide)
  have h31 : c 9 ≠ c 17 := hc (9, 17) (by decide)
  have h32 : c 9 ≠ c 25 := hc (9, 25) (by decide)
  have h33 : c 10 ≠ c 19 := hc (10, 19) (by decide)
  have h34 : c 10 ≠ c 23 := hc (10, 23) (by decide)
  have h35 : c 10 ≠ c 24 := hc (10, 24) (by decide)
  have h36 : c 12 ≠ c 20 := hc (12, 20) (by decide)
  have h37 : c 12 ≠ c 24 := hc (12, 24) (by decide)
  have h38 : c 13 ≠ c 14 := hc (13, 14) (by decide)
  have h39 : c 13 ≠ c 18 := hc (13, 18) (by decide)
  have h40 : c 13 ≠ c 25 := hc (13, 25) (by decide)
  have h41 : c 14 ≠ c 17 := hc (14, 17) (by decide)
  have h42 : c 15 ≠ c 22 := hc (15, 22) (by decide)
  have h43 : c 16 ≠ c 22 := hc (16, 22) (by decide)
  have h44 : c 16 ≠ c 25 := hc (16, 25) (by decide)
  have h45 : c 17 ≠ c 21 := hc (17, 21) (by decide)
  have h46 : c 18 ≠ c 21 := hc (18, 21) (by decide)
  have h47 : c 19 ≠ c 20 := hc (19, 20) (by decide)
  have h48 : c 20 ≠ c 22 := hc (20, 22) (by decide)
  have h49 : c 21 ≠ c 25 := hc (21, 25) (by decide)
  have h50 : c 23 ≠ c 24 := hc (23, 24) (by decide)
  clear hc
  generalize c 0 = c0 at *
  generalize c 1 = c1 at *
  generalize c 2 = c2 at *
  generalize c 3 = c3 at *
  generalize c 4 = c4 at *
  generalize c 5 = c5 at *
  generalize c 6 = c6 at *
  generalize c 7 = c7 at *
  generalize c 8 = c8 at *
  generalize c 9 = c9 at *
  generalize c 10 = c10 at *
  generalize c 11 = c11 at *
  generalize c 12 = c12 at *
  generalize c 13 = c13 at *
  generalize c 14 = c14 at *
  generalize c 15 = c15 at *
  generalize c 16 = c16 at *
  generalize c 17 = c17 at *
  generalize c 18 = c18 at *
  generalize c 19 = c19 at *
  generalize c 20 = c20 at *
  generalize c 21 = c21 at *
  generalize c 22 = c22 at *
  generalize c 23 = c23 at *
  generalize c 24 = c24 at *
  generalize c 25 = c25 at *
  generalize c 26 = c26 at *
  subst hA
  subst hB
  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h40 rfl | skip
  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h39 rfl | skip
  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h49 rfl | skip
  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h45 rfl | skip
  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h41 rfl | skip
  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
    · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h44 rfl | skip
      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
      · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
      · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
        · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
          · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
        · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
          · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
    · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
                  · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | exact h29 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
    · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h44 rfl | skip
      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
      · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
      · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
        · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
          · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
          · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
        · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
          · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
    · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | exact h29 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
                · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
            · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h43 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h23 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                  rcases F3 c10 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | exact h34 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h48 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
                  · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h34 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h50 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
                        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h33 rfl | skip
                          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | exact h37 rfl | skip
