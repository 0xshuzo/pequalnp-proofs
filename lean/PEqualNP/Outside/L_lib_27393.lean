import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27393

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27393

open PEqualNP.Outside.L_lib_27393 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27393 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 7), (0, 8), (0, 10), (0, 13), (0, 18), (0, 19), (0, 21), (0, 24), (1, 6), (1, 9), (1, 11), (1, 23), (1, 26), (1, 30), (2, 12), (2, 28), (3, 15), (3, 23), (3, 25), (3, 29), (4, 25), (4, 26), (4, 30), (5, 12), (5, 17), (5, 21), (5, 24), (6, 9), (6, 14), (6, 31), (7, 16), (7, 22), (8, 11), (8, 20), (9, 31), (9, 32), (10, 11), (10, 17), (11, 15), (11, 16), (12, 19), (12, 27), (13, 16), (13, 28), (14, 30), (14, 31), (15, 23), (16, 20), (17, 19), (17, 22), (18, 20), (18, 27), (20, 28), (21, 22), (22, 29), (23, 25), (24, 27), (25, 29), (26, 32), (27, 28), (31, 32)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 0 ≠ col 2 := h (0, 2) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 0 = 0 ∧ c 2 = 1 :=
    ⟨fun v => sg (col 0) (col 2) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 2 := hc (0, 2) (by decide)
  have h1 : c 0 ≠ c 7 := hc (0, 7) (by decide)
  have h2 : c 0 ≠ c 8 := hc (0, 8) (by decide)
  have h3 : c 0 ≠ c 10 := hc (0, 10) (by decide)
  have h4 : c 0 ≠ c 13 := hc (0, 13) (by decide)
  have h5 : c 0 ≠ c 18 := hc (0, 18) (by decide)
  have h6 : c 0 ≠ c 19 := hc (0, 19) (by decide)
  have h7 : c 0 ≠ c 21 := hc (0, 21) (by decide)
  have h8 : c 0 ≠ c 24 := hc (0, 24) (by decide)
  have h9 : c 1 ≠ c 6 := hc (1, 6) (by decide)
  have h10 : c 1 ≠ c 9 := hc (1, 9) (by decide)
  have h11 : c 1 ≠ c 11 := hc (1, 11) (by decide)
  have h12 : c 1 ≠ c 23 := hc (1, 23) (by decide)
  have h13 : c 1 ≠ c 26 := hc (1, 26) (by decide)
  have h14 : c 1 ≠ c 30 := hc (1, 30) (by decide)
  have h15 : c 2 ≠ c 12 := hc (2, 12) (by decide)
  have h16 : c 2 ≠ c 28 := hc (2, 28) (by decide)
  have h17 : c 3 ≠ c 15 := hc (3, 15) (by decide)
  have h18 : c 3 ≠ c 23 := hc (3, 23) (by decide)
  have h19 : c 3 ≠ c 25 := hc (3, 25) (by decide)
  have h20 : c 3 ≠ c 29 := hc (3, 29) (by decide)
  have h21 : c 4 ≠ c 25 := hc (4, 25) (by decide)
  have h22 : c 4 ≠ c 26 := hc (4, 26) (by decide)
  have h23 : c 4 ≠ c 30 := hc (4, 30) (by decide)
  have h24 : c 5 ≠ c 12 := hc (5, 12) (by decide)
  have h25 : c 5 ≠ c 17 := hc (5, 17) (by decide)
  have h26 : c 5 ≠ c 21 := hc (5, 21) (by decide)
  have h27 : c 5 ≠ c 24 := hc (5, 24) (by decide)
  have h28 : c 6 ≠ c 9 := hc (6, 9) (by decide)
  have h29 : c 6 ≠ c 14 := hc (6, 14) (by decide)
  have h30 : c 6 ≠ c 31 := hc (6, 31) (by decide)
  have h31 : c 7 ≠ c 16 := hc (7, 16) (by decide)
  have h32 : c 7 ≠ c 22 := hc (7, 22) (by decide)
  have h33 : c 8 ≠ c 11 := hc (8, 11) (by decide)
  have h34 : c 8 ≠ c 20 := hc (8, 20) (by decide)
  have h35 : c 9 ≠ c 31 := hc (9, 31) (by decide)
  have h36 : c 9 ≠ c 32 := hc (9, 32) (by decide)
  have h37 : c 10 ≠ c 11 := hc (10, 11) (by decide)
  have h38 : c 10 ≠ c 17 := hc (10, 17) (by decide)
  have h39 : c 11 ≠ c 15 := hc (11, 15) (by decide)
  have h40 : c 11 ≠ c 16 := hc (11, 16) (by decide)
  have h41 : c 12 ≠ c 19 := hc (12, 19) (by decide)
  have h42 : c 12 ≠ c 27 := hc (12, 27) (by decide)
  have h43 : c 13 ≠ c 16 := hc (13, 16) (by decide)
  have h44 : c 13 ≠ c 28 := hc (13, 28) (by decide)
  have h45 : c 14 ≠ c 30 := hc (14, 30) (by decide)
  have h46 : c 14 ≠ c 31 := hc (14, 31) (by decide)
  have h47 : c 15 ≠ c 23 := hc (15, 23) (by decide)
  have h48 : c 16 ≠ c 20 := hc (16, 20) (by decide)
  have h49 : c 17 ≠ c 19 := hc (17, 19) (by decide)
  have h50 : c 17 ≠ c 22 := hc (17, 22) (by decide)
  have h51 : c 18 ≠ c 20 := hc (18, 20) (by decide)
  have h52 : c 18 ≠ c 27 := hc (18, 27) (by decide)
  have h53 : c 20 ≠ c 28 := hc (20, 28) (by decide)
  have h54 : c 21 ≠ c 22 := hc (21, 22) (by decide)
  have h55 : c 22 ≠ c 29 := hc (22, 29) (by decide)
  have h56 : c 23 ≠ c 25 := hc (23, 25) (by decide)
  have h57 : c 24 ≠ c 27 := hc (24, 27) (by decide)
  have h58 : c 25 ≠ c 29 := hc (25, 29) (by decide)
  have h59 : c 26 ≠ c 32 := hc (26, 32) (by decide)
  have h60 : c 27 ≠ c 28 := hc (27, 28) (by decide)
  have h61 : c 31 ≠ c 32 := hc (31, 32) (by decide)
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
  rcases F3 c28 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
  · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h53 rfl | skip
    · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h34 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h51 rfl | skip
      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h60 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h57 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
      · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h38 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h32 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h54 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h50 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h49 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h38 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
        · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h48 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h38 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h32 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
      · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h41 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
        · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h49 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h38 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h48 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h43 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
        · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h32 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h48 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h38 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h48 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h43 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
    · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h34 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h51 rfl | skip
      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h60 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h42 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h57 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | skip
      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
      · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h48 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h38 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h32 rfl | skip
        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
      · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h38 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h32 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h54 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h50 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h49 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h38 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h44 rfl | skip
    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
    · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h60 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h52 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h57 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | skip
      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
      · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h48 rfl | skip
        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h54 rfl | skip
        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h50 rfl | skip
        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h49 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h38 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h40 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h34 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h38 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h32 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h54 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h50 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h49 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h38 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h41 rfl | skip
      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h42 rfl | skip
      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
        · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h51 rfl | exact h53 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h48 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
              · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
              · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                  · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                    · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                    · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                      rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                      rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                      rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                        rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
            · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
                · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                  · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                    · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
            · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
        · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
          · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h48 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
                · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                  · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                    · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                            rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                            rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                            · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                        rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                        · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                  · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
                  · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                    · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                      · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
          · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h34 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h32 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
                  · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                    rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
                  · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
                    · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
                      · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                            · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                              rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                              rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                              rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                              · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                    · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
                      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                      · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                        · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                          rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                          rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                          rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                          rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                          · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                  rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
              · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h49 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h25 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | exact h54 rfl | skip
      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h52 rfl | skip
        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h57 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
        · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h49 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h38 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
          · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h48 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h40 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
          · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h34 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h43 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
        · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h50 rfl | exact h54 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h32 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h43 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h48 rfl | exact h51 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h34 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h40 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h37 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
              · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h38 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h51 rfl | skip
            · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h48 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h40 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                    rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                    rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                    rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                    · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h34 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h43 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h31 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h50 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
                · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h28 rfl | skip
                  rcases F3 c31 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h35 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h46 rfl | skip
                  rcases F3 c30 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h45 rfl | skip
                  rcases F3 c32 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h61 rfl | skip
                  rcases F3 c26 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h59 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
                  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c29 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h55 rfl | exact h58 rfl | skip
                  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h56 rfl | skip
                    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h39 rfl | exact h47 rfl | skip
