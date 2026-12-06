import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27396

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27396

open PEqualNP.Outside.L_lib_27396 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27396 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 20), (0, 29), (0, 30), (1, 4), (1, 14), (1, 23), (1, 31), (2, 3), (2, 17), (2, 20), (2, 21), (3, 7), (3, 29), (4, 13), (4, 29), (5, 19), (5, 20), (5, 21), (5, 30), (6, 29), (6, 31), (6, 32), (7, 15), (7, 17), (7, 32), (8, 19), (8, 24), (8, 27), (9, 10), (9, 24), (9, 25), (9, 29), (10, 24), (10, 25), (10, 27), (11, 16), (11, 29), (11, 30), (12, 23), (12, 28), (12, 29), (13, 15), (13, 31), (13, 32), (14, 16), (14, 29), (15, 29), (16, 23), (16, 28), (17, 22), (17, 26), (18, 23), (18, 29), (18, 31), (19, 25), (19, 28), (20, 22), (21, 29), (22, 29), (25, 27), (26, 29), (26, 32), (28, 30)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 9 ≠ col 29 := h (9, 29) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 9 = 0 ∧ c 29 = 1 :=
    ⟨fun v => sg (col 9) (col 29) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 20 := hc (0, 20) (by decide)
  have h1 : c 0 ≠ c 29 := hc (0, 29) (by decide)
  have h2 : c 0 ≠ c 30 := hc (0, 30) (by decide)
  have h3 : c 1 ≠ c 4 := hc (1, 4) (by decide)
  have h4 : c 1 ≠ c 14 := hc (1, 14) (by decide)
  have h5 : c 1 ≠ c 23 := hc (1, 23) (by decide)
  have h6 : c 1 ≠ c 31 := hc (1, 31) (by decide)
  have h7 : c 2 ≠ c 3 := hc (2, 3) (by decide)
  have h8 : c 2 ≠ c 17 := hc (2, 17) (by decide)
  have h9 : c 2 ≠ c 20 := hc (2, 20) (by decide)
  have h10 : c 2 ≠ c 21 := hc (2, 21) (by decide)
  have h11 : c 3 ≠ c 7 := hc (3, 7) (by decide)
  have h12 : c 3 ≠ c 29 := hc (3, 29) (by decide)
  have h13 : c 4 ≠ c 13 := hc (4, 13) (by decide)
  have h14 : c 4 ≠ c 29 := hc (4, 29) (by decide)
  have h15 : c 5 ≠ c 19 := hc (5, 19) (by decide)
  have h16 : c 5 ≠ c 20 := hc (5, 20) (by decide)
  have h17 : c 5 ≠ c 21 := hc (5, 21) (by decide)
  have h18 : c 5 ≠ c 30 := hc (5, 30) (by decide)
  have h19 : c 6 ≠ c 29 := hc (6, 29) (by decide)
  have h20 : c 6 ≠ c 31 := hc (6, 31) (by decide)
  have h21 : c 6 ≠ c 32 := hc (6, 32) (by decide)
  have h22 : c 7 ≠ c 15 := hc (7, 15) (by decide)
  have h23 : c 7 ≠ c 17 := hc (7, 17) (by decide)
  have h24 : c 7 ≠ c 32 := hc (7, 32) (by decide)
  have h25 : c 8 ≠ c 19 := hc (8, 19) (by decide)
  have h26 : c 8 ≠ c 24 := hc (8, 24) (by decide)
  have h27 : c 8 ≠ c 27 := hc (8, 27) (by decide)
  have h28 : c 9 ≠ c 10 := hc (9, 10) (by decide)
  have h29 : c 9 ≠ c 24 := hc (9, 24) (by decide)
  have h30 : c 9 ≠ c 25 := hc (9, 25) (by decide)
  have h31 : c 9 ≠ c 29 := hc (9, 29) (by decide)
  have h32 : c 10 ≠ c 24 := hc (10, 24) (by decide)
  have h33 : c 10 ≠ c 25 := hc (10, 25) (by decide)
  have h34 : c 10 ≠ c 27 := hc (10, 27) (by decide)
  have h35 : c 11 ≠ c 16 := hc (11, 16) (by decide)
  have h36 : c 11 ≠ c 29 := hc (11, 29) (by decide)
  have h37 : c 11 ≠ c 30 := hc (11, 30) (by decide)
  have h38 : c 12 ≠ c 23 := hc (12, 23) (by decide)
  have h39 : c 12 ≠ c 28 := hc (12, 28) (by decide)
  have h40 : c 12 ≠ c 29 := hc (12, 29) (by decide)
  have h41 : c 13 ≠ c 15 := hc (13, 15) (by decide)
  have h42 : c 13 ≠ c 31 := hc (13, 31) (by decide)
  have h43 : c 13 ≠ c 32 := hc (13, 32) (by decide)
  have h44 : c 14 ≠ c 16 := hc (14, 16) (by decide)
  have h45 : c 14 ≠ c 29 := hc (14, 29) (by decide)
  have h46 : c 15 ≠ c 29 := hc (15, 29) (by decide)
  have h47 : c 16 ≠ c 23 := hc (16, 23) (by decide)
  have h48 : c 16 ≠ c 28 := hc (16, 28) (by decide)
  have h49 : c 17 ≠ c 22 := hc (17, 22) (by decide)
  have h50 : c 17 ≠ c 26 := hc (17, 26) (by decide)
  have h51 : c 18 ≠ c 23 := hc (18, 23) (by decide)
  have h52 : c 18 ≠ c 29 := hc (18, 29) (by decide)
  have h53 : c 18 ≠ c 31 := hc (18, 31) (by decide)
  have h54 : c 19 ≠ c 25 := hc (19, 25) (by decide)
  have h55 : c 19 ≠ c 28 := hc (19, 28) (by decide)
  have h56 : c 20 ≠ c 22 := hc (20, 22) (by decide)
  have h57 : c 21 ≠ c 29 := hc (21, 29) (by decide)
  have h58 : c 22 ≠ c 29 := hc (22, 29) (by decide)
  have h59 : c 25 ≠ c 27 := hc (25, 27) (by decide)
  have h60 : c 26 ≠ c 29 := hc (26, 29) (by decide)
  have h61 : c 26 ≠ c 32 := hc (26, 32) (by decide)
  have h62 : c 28 ≠ c 30 := hc (28, 30) (by decide)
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
  generalize c 27 = c27 at *
  generalize c 28 = c28 at *
  generalize c 29 = c29 at *
  generalize c 30 = c30 at *
  generalize c 31 = c31 at *
  generalize c 32 = c32 at *
  subst hA
  subst hB
  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h33 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h32 rfl | skip
      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h59 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h54 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
      · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h16 rfl | skip
        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h58 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
        · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
            · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
        · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
          · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
      · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h16 rfl | skip
        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h57 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h10 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h12 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h33 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h32 rfl | skip
      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h59 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h54 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
      · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h16 rfl | skip
        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h58 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
        · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
            · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
              · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
        · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
          · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
      · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h16 rfl | skip
        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h57 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h10 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h12 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h33 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h32 rfl | skip
      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h59 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h54 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
      · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h16 rfl | skip
        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h58 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
        · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
      · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h57 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h58 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h49 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h43 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h61 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h41 rfl | exact h46 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h61 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h41 rfl | exact h46 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h61 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h41 rfl | exact h46 rfl | skip
                · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
            · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                  · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h12 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                  rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                  rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                        · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                        · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                  · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
              · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                  · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h10 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h12 rfl | skip
          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
            rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
              · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
                · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
          · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h33 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h32 rfl | skip
      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h59 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h54 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
      · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h16 rfl | skip
        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h18 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h58 rfl | skip
        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
        · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h49 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                    · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h60 rfl | exact h61 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h50 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h17 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | exact h12 rfl | skip
      · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h57 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h58 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h49 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
              · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h43 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h61 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h41 rfl | exact h46 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h61 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h41 rfl | exact h46 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h61 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h11 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h41 rfl | exact h46 rfl | skip
                · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
            · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                  · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h12 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h61 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                  rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
              · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                  rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h47 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | exact h53 rfl | skip
                  · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                        · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                        · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h53 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | exact h14 rfl | skip
                · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h13 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h42 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h51 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h38 rfl | skip
                        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | exact h45 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h23 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
                rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                  · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
              · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
                  · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h41 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
                      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | exact h21 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h10 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h12 rfl | skip
          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
            rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
              · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
                · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
          · rcases F3 c28 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h62 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h48 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                  · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h45 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
              · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h47 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h52 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h14 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h56 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h43 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                  · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h53 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h42 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h46 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h22 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
                      · rcases F3 c32 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
                        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h24 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h23 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h60 rfl | exact h61 rfl | skip
