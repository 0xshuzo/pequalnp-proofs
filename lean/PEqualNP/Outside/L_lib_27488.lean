import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27488

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27488

open PEqualNP.Outside.L_lib_27488 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27488 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 19), (0, 20), (0, 29), (0, 36), (1, 5), (1, 14), (1, 31), (1, 37), (2, 15), (2, 16), (2, 22), (2, 29), (2, 38), (3, 7), (3, 19), (3, 31), (3, 32), (4, 8), (4, 9), (4, 18), (4, 24), (4, 35), (5, 19), (5, 32), (6, 8), (6, 21), (6, 24), (6, 34), (6, 35), (7, 9), (7, 14), (7, 24), (8, 13), (8, 22), (8, 28), (9, 23), (9, 32), (10, 23), (10, 33), (10, 36), (10, 39), (11, 25), (11, 28), (11, 33), (12, 25), (12, 33), (12, 36), (13, 14), (13, 36), (14, 21), (14, 32), (15, 30), (15, 32), (16, 21), (16, 32), (16, 34), (17, 23), (17, 27), (17, 28), (17, 33), (18, 30), (18, 32), (19, 37), (20, 24), (20, 26), (20, 34), (21, 31), (22, 30), (22, 31), (22, 37), (23, 25), (24, 27), (25, 26), (25, 34), (25, 39), (26, 29), (26, 37), (26, 38), (27, 32), (27, 36), (28, 36), (28, 39), (29, 37), (30, 35), (31, 35), (32, 38)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 14 ≠ col 32 := h (14, 32) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 14 = 0 ∧ c 32 = 1 :=
    ⟨fun v => sg (col 14) (col 32) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 7 := hc (0, 7) (by decide)
  have h1 : c 0 ≠ c 19 := hc (0, 19) (by decide)
  have h2 : c 0 ≠ c 20 := hc (0, 20) (by decide)
  have h3 : c 0 ≠ c 29 := hc (0, 29) (by decide)
  have h4 : c 0 ≠ c 36 := hc (0, 36) (by decide)
  have h5 : c 1 ≠ c 5 := hc (1, 5) (by decide)
  have h6 : c 1 ≠ c 14 := hc (1, 14) (by decide)
  have h7 : c 1 ≠ c 31 := hc (1, 31) (by decide)
  have h8 : c 1 ≠ c 37 := hc (1, 37) (by decide)
  have h9 : c 2 ≠ c 15 := hc (2, 15) (by decide)
  have h10 : c 2 ≠ c 16 := hc (2, 16) (by decide)
  have h11 : c 2 ≠ c 22 := hc (2, 22) (by decide)
  have h12 : c 2 ≠ c 29 := hc (2, 29) (by decide)
  have h13 : c 2 ≠ c 38 := hc (2, 38) (by decide)
  have h14 : c 3 ≠ c 7 := hc (3, 7) (by decide)
  have h15 : c 3 ≠ c 19 := hc (3, 19) (by decide)
  have h16 : c 3 ≠ c 31 := hc (3, 31) (by decide)
  have h17 : c 3 ≠ c 32 := hc (3, 32) (by decide)
  have h18 : c 4 ≠ c 8 := hc (4, 8) (by decide)
  have h19 : c 4 ≠ c 9 := hc (4, 9) (by decide)
  have h20 : c 4 ≠ c 18 := hc (4, 18) (by decide)
  have h21 : c 4 ≠ c 24 := hc (4, 24) (by decide)
  have h22 : c 4 ≠ c 35 := hc (4, 35) (by decide)
  have h23 : c 5 ≠ c 19 := hc (5, 19) (by decide)
  have h24 : c 5 ≠ c 32 := hc (5, 32) (by decide)
  have h25 : c 6 ≠ c 8 := hc (6, 8) (by decide)
  have h26 : c 6 ≠ c 21 := hc (6, 21) (by decide)
  have h27 : c 6 ≠ c 24 := hc (6, 24) (by decide)
  have h28 : c 6 ≠ c 34 := hc (6, 34) (by decide)
  have h29 : c 6 ≠ c 35 := hc (6, 35) (by decide)
  have h30 : c 7 ≠ c 9 := hc (7, 9) (by decide)
  have h31 : c 7 ≠ c 14 := hc (7, 14) (by decide)
  have h32 : c 7 ≠ c 24 := hc (7, 24) (by decide)
  have h33 : c 8 ≠ c 13 := hc (8, 13) (by decide)
  have h34 : c 8 ≠ c 22 := hc (8, 22) (by decide)
  have h35 : c 8 ≠ c 28 := hc (8, 28) (by decide)
  have h36 : c 9 ≠ c 23 := hc (9, 23) (by decide)
  have h37 : c 9 ≠ c 32 := hc (9, 32) (by decide)
  have h38 : c 10 ≠ c 23 := hc (10, 23) (by decide)
  have h39 : c 10 ≠ c 33 := hc (10, 33) (by decide)
  have h40 : c 10 ≠ c 36 := hc (10, 36) (by decide)
  have h41 : c 10 ≠ c 39 := hc (10, 39) (by decide)
  have h42 : c 11 ≠ c 25 := hc (11, 25) (by decide)
  have h43 : c 11 ≠ c 28 := hc (11, 28) (by decide)
  have h44 : c 11 ≠ c 33 := hc (11, 33) (by decide)
  have h45 : c 12 ≠ c 25 := hc (12, 25) (by decide)
  have h46 : c 12 ≠ c 33 := hc (12, 33) (by decide)
  have h47 : c 12 ≠ c 36 := hc (12, 36) (by decide)
  have h48 : c 13 ≠ c 14 := hc (13, 14) (by decide)
  have h49 : c 13 ≠ c 36 := hc (13, 36) (by decide)
  have h50 : c 14 ≠ c 21 := hc (14, 21) (by decide)
  have h51 : c 14 ≠ c 32 := hc (14, 32) (by decide)
  have h52 : c 15 ≠ c 30 := hc (15, 30) (by decide)
  have h53 : c 15 ≠ c 32 := hc (15, 32) (by decide)
  have h54 : c 16 ≠ c 21 := hc (16, 21) (by decide)
  have h55 : c 16 ≠ c 32 := hc (16, 32) (by decide)
  have h56 : c 16 ≠ c 34 := hc (16, 34) (by decide)
  have h57 : c 17 ≠ c 23 := hc (17, 23) (by decide)
  have h58 : c 17 ≠ c 27 := hc (17, 27) (by decide)
  have h59 : c 17 ≠ c 28 := hc (17, 28) (by decide)
  have h60 : c 17 ≠ c 33 := hc (17, 33) (by decide)
  have h61 : c 18 ≠ c 30 := hc (18, 30) (by decide)
  have h62 : c 18 ≠ c 32 := hc (18, 32) (by decide)
  have h63 : c 19 ≠ c 37 := hc (19, 37) (by decide)
  have h64 : c 20 ≠ c 24 := hc (20, 24) (by decide)
  have h65 : c 20 ≠ c 26 := hc (20, 26) (by decide)
  have h66 : c 20 ≠ c 34 := hc (20, 34) (by decide)
  have h67 : c 21 ≠ c 31 := hc (21, 31) (by decide)
  have h68 : c 22 ≠ c 30 := hc (22, 30) (by decide)
  have h69 : c 22 ≠ c 31 := hc (22, 31) (by decide)
  have h70 : c 22 ≠ c 37 := hc (22, 37) (by decide)
  have h71 : c 23 ≠ c 25 := hc (23, 25) (by decide)
  have h72 : c 24 ≠ c 27 := hc (24, 27) (by decide)
  have h73 : c 25 ≠ c 26 := hc (25, 26) (by decide)
  have h74 : c 25 ≠ c 34 := hc (25, 34) (by decide)
  have h75 : c 25 ≠ c 39 := hc (25, 39) (by decide)
  have h76 : c 26 ≠ c 29 := hc (26, 29) (by decide)
  have h77 : c 26 ≠ c 37 := hc (26, 37) (by decide)
  have h78 : c 26 ≠ c 38 := hc (26, 38) (by decide)
  have h79 : c 27 ≠ c 32 := hc (27, 32) (by decide)
  have h80 : c 27 ≠ c 36 := hc (27, 36) (by decide)
  have h81 : c 28 ≠ c 36 := hc (28, 36) (by decide)
  have h82 : c 28 ≠ c 39 := hc (28, 39) (by decide)
  have h83 : c 29 ≠ c 37 := hc (29, 37) (by decide)
  have h84 : c 30 ≠ c 35 := hc (30, 35) (by decide)
  have h85 : c 31 ≠ c 35 := hc (31, 35) (by decide)
  have h86 : c 32 ≠ c 38 := hc (32, 38) (by decide)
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
  generalize c 33 = c33 at *
  generalize c 34 = c34 at *
  generalize c 35 = c35 at *
  generalize c 36 = c36 at *
  generalize c 37 = c37 at *
  generalize c 38 = c38 at *
  generalize c 39 = c39 at *
  subst hA
  subst hB
  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
  · rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
    · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
        · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h67 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h54 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                  · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h37 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h31 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h52 rfl | exact h53 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | exact h22 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h84 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | exact h29 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                        rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h84 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                      · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                        rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                      · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h69 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h55 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h29 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h50 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
        · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h67 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
          · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h37 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h12 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h54 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h78 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h63 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
        · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h67 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
          · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                  rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h54 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
          · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h37 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
            · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h31 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h52 rfl | exact h53 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | exact h22 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h84 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | exact h29 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h84 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                    · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                    · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
          · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h69 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h55 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
            rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h29 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h50 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
            rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
    · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h63 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
        · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h67 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
          · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h69 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h54 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                    · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                    · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h84 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | exact h29 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h84 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h52 rfl | exact h53 rfl | skip
          · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h37 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h69 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h54 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
            rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h31 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
          · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h55 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
              · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                  rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h34 rfl | skip
            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
        · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h31 rfl | skip
          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
          · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h34 rfl | skip
          · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
              · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
        · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h67 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
              · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h69 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h54 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                      · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                        rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                      · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                      · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                        rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h84 rfl | skip
                        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | exact h29 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h84 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h52 rfl | exact h53 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h37 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h69 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h54 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h31 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h55 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                · rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h34 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
  · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h24 rfl | skip
    rcases F3 c7 with rfl | rfl | rfl <;> first | exact h31 rfl | skip
    · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
      · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h67 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
        · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
          · rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h63 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h83 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h3 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
            rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
          · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h12 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h78 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h71 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h58 rfl | skip
                    rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h59 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h60 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h39 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h40 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | exact h47 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h79 rfl | exact h80 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h72 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h58 rfl | skip
                    rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h59 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h60 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | exact h47 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h71 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h34 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                    · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                      rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                      rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | exact h82 rfl | skip
                    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h21 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h58 rfl | skip
                      rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h59 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h81 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                      rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | exact h82 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
        · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
          · rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h63 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h83 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h3 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
            rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
          · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
              rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
            · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h12 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
              rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h78 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h71 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
                    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | skip
                      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                        rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | skip
                        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h82 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                        rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h46 rfl | skip
                        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h60 rfl | skip
                        rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h59 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                    · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h46 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h60 rfl | skip
                      rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h59 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h79 rfl | exact h80 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h72 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h47 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h46 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h60 rfl | skip
                    rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h59 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
                · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h71 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
                  · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h85 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h62 rfl | skip
                    rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | skip
                    rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h82 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                    rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
                    · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                      rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h58 rfl | skip
                      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                      rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | skip
                      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                    · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
                      · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                          · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | exact h47 rfl | skip
                          · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | exact h47 rfl | skip
                        · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
                          · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | exact h47 rfl | skip
                          · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                              rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                            · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                              rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                              rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | exact h47 rfl | skip
                      · rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
                        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                          rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                          rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | exact h44 rfl | skip
                        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                          rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h57 rfl | exact h59 rfl | skip
                          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h60 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | exact h47 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
        rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h63 rfl | skip
        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h52 rfl | exact h53 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h27 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | exact h22 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h49 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h84 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h22 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
                    rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h84 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | exact h29 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                    rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | skip
                    rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                    rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h84 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                    · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                      rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h85 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h22 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h84 rfl | skip
                      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h61 rfl | exact h62 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                    rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                    rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                  · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
                    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
                      rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h77 rfl | exact h78 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h76 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                    · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                      rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
                  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h67 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
            rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
        · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
          rcases F3 c38 with rfl | rfl | rfl <;> first | exact h78 rfl | exact h86 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h70 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h69 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h55 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h53 rfl | skip
          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h68 rfl | skip
          rcases F3 c35 with rfl | rfl | rfl <;> first | exact h84 rfl | exact h85 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h62 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h34 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h29 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h50 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h32 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h64 rfl | skip
          rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | exact h66 rfl | skip
    · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h17 rfl | skip
      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h16 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h37 rfl | skip
      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h67 rfl | skip
      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h54 rfl | exact h55 rfl | skip
      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
        rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h63 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
        rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
        rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
            rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
            rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
          · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h12 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h78 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h71 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h48 rfl | exact h49 rfl | skip
              · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h56 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h71 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h72 rfl | exact h79 rfl | skip
                rcases F3 c36 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h80 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h49 rfl | skip
                rcases F3 c28 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h81 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h40 rfl | skip
                rcases F3 c39 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h75 rfl | exact h82 rfl | skip
              · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
        · rcases F3 c37 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | exact h70 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h83 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
            rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
              · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
              · rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h69 rfl | skip
            · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
              · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h78 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
                · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                  rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h78 rfl | skip
                  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                  rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                  rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                  rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
              · rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h12 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h86 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
            · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h78 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h64 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h27 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
              · rcases F3 c26 with rfl | rfl | rfl <;> first | exact h76 rfl | exact h77 rfl | skip
                rcases F3 c38 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h78 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h65 rfl | skip
                rcases F3 c34 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h66 rfl | skip
                rcases F3 c25 with rfl | rfl | rfl <;> first | exact h73 rfl | exact h74 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h28 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h32 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h21 rfl | skip
                rcases F3 c35 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h29 rfl | exact h85 rfl | skip
