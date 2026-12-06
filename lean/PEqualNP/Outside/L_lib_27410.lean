import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27410

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27410

open PEqualNP.Outside.L_lib_27410 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27410 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 15), (0, 24), (0, 29), (0, 32), (1, 6), (1, 17), (1, 26), (1, 32), (2, 10), (2, 20), (2, 24), (2, 29), (3, 4), (3, 14), (3, 21), (3, 23), (3, 28), (4, 17), (4, 18), (4, 26), (4, 30), (5, 7), (5, 19), (5, 20), (5, 29), (5, 31), (6, 19), (6, 22), (6, 25), (6, 30), (7, 13), (7, 19), (7, 25), (8, 9), (8, 13), (8, 17), (8, 18), (8, 25), (9, 15), (9, 29), (10, 21), (10, 27), (11, 21), (11, 23), (11, 27), (11, 28), (12, 15), (12, 16), (12, 26), (12, 32), (13, 22), (13, 31), (14, 18), (14, 20), (14, 31), (15, 27), (16, 23), (16, 26), (16, 27), (17, 22), (18, 30), (18, 33), (19, 24), (19, 29), (19, 30), (19, 32), (20, 21), (22, 33), (23, 26), (23, 33), (24, 27), (25, 33), (31, 33)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 5 ≠ col 19 := h (5, 19) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 5 = 0 ∧ c 19 = 1 :=
    ⟨fun v => sg (col 5) (col 19) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 15 := hc (0, 15) (by decide)
  have h1 : c 0 ≠ c 24 := hc (0, 24) (by decide)
  have h2 : c 0 ≠ c 29 := hc (0, 29) (by decide)
  have h3 : c 0 ≠ c 32 := hc (0, 32) (by decide)
  have h4 : c 1 ≠ c 6 := hc (1, 6) (by decide)
  have h5 : c 1 ≠ c 17 := hc (1, 17) (by decide)
  have h6 : c 1 ≠ c 26 := hc (1, 26) (by decide)
  have h7 : c 1 ≠ c 32 := hc (1, 32) (by decide)
  have h8 : c 2 ≠ c 10 := hc (2, 10) (by decide)
  have h9 : c 2 ≠ c 20 := hc (2, 20) (by decide)
  have h10 : c 2 ≠ c 24 := hc (2, 24) (by decide)
  have h11 : c 2 ≠ c 29 := hc (2, 29) (by decide)
  have h12 : c 3 ≠ c 4 := hc (3, 4) (by decide)
  have h13 : c 3 ≠ c 14 := hc (3, 14) (by decide)
  have h14 : c 3 ≠ c 21 := hc (3, 21) (by decide)
  have h15 : c 3 ≠ c 23 := hc (3, 23) (by decide)
  have h16 : c 3 ≠ c 28 := hc (3, 28) (by decide)
  have h17 : c 4 ≠ c 17 := hc (4, 17) (by decide)
  have h18 : c 4 ≠ c 18 := hc (4, 18) (by decide)
  have h19 : c 4 ≠ c 26 := hc (4, 26) (by decide)
  have h20 : c 4 ≠ c 30 := hc (4, 30) (by decide)
  have h21 : c 5 ≠ c 7 := hc (5, 7) (by decide)
  have h22 : c 5 ≠ c 19 := hc (5, 19) (by decide)
  have h23 : c 5 ≠ c 20 := hc (5, 20) (by decide)
  have h24 : c 5 ≠ c 29 := hc (5, 29) (by decide)
  have h25 : c 5 ≠ c 31 := hc (5, 31) (by decide)
  have h26 : c 6 ≠ c 19 := hc (6, 19) (by decide)
  have h27 : c 6 ≠ c 22 := hc (6, 22) (by decide)
  have h28 : c 6 ≠ c 25 := hc (6, 25) (by decide)
  have h29 : c 6 ≠ c 30 := hc (6, 30) (by decide)
  have h30 : c 7 ≠ c 13 := hc (7, 13) (by decide)
  have h31 : c 7 ≠ c 19 := hc (7, 19) (by decide)
  have h32 : c 7 ≠ c 25 := hc (7, 25) (by decide)
  have h33 : c 8 ≠ c 9 := hc (8, 9) (by decide)
  have h34 : c 8 ≠ c 13 := hc (8, 13) (by decide)
  have h35 : c 8 ≠ c 17 := hc (8, 17) (by decide)
  have h36 : c 8 ≠ c 18 := hc (8, 18) (by decide)
  have h37 : c 8 ≠ c 25 := hc (8, 25) (by decide)
  have h38 : c 9 ≠ c 15 := hc (9, 15) (by decide)
  have h39 : c 9 ≠ c 29 := hc (9, 29) (by decide)
  have h40 : c 10 ≠ c 21 := hc (10, 21) (by decide)
  have h41 : c 10 ≠ c 27 := hc (10, 27) (by decide)
  have h42 : c 11 ≠ c 21 := hc (11, 21) (by decide)
  have h43 : c 11 ≠ c 23 := hc (11, 23) (by decide)
  have h44 : c 11 ≠ c 27 := hc (11, 27) (by decide)
  have h45 : c 11 ≠ c 28 := hc (11, 28) (by decide)
  have h46 : c 12 ≠ c 15 := hc (12, 15) (by decide)
  have h47 : c 12 ≠ c 16 := hc (12, 16) (by decide)
  have h48 : c 12 ≠ c 26 := hc (12, 26) (by decide)
  have h49 : c 12 ≠ c 32 := hc (12, 32) (by decide)
  have h50 : c 13 ≠ c 22 := hc (13, 22) (by decide)
  have h51 : c 13 ≠ c 31 := hc (13, 31) (by decide)
  have h52 : c 14 ≠ c 18 := hc (14, 18) (by decide)
  have h53 : c 14 ≠ c 20 := hc (14, 20) (by decide)
  have h54 : c 14 ≠ c 31 := hc (14, 31) (by decide)
  have h55 : c 15 ≠ c 27 := hc (15, 27) (by decide)
  have h56 : c 16 ≠ c 23 := hc (16, 23) (by decide)
  have h57 : c 16 ≠ c 26 := hc (16, 26) (by decide)
  have h58 : c 16 ≠ c 27 := hc (16, 27) (by decide)
  have h59 : c 17 ≠ c 22 := hc (17, 22) (by decide)
  have h60 : c 18 ≠ c 30 := hc (18, 30) (by decide)
  have h61 : c 18 ≠ c 33 := hc (18, 33) (by decide)
  have h62 : c 19 ≠ c 24 := hc (19, 24) (by decide)
  have h63 : c 19 ≠ c 29 := hc (19, 29) (by decide)
  have h64 : c 19 ≠ c 30 := hc (19, 30) (by decide)
  have h65 : c 19 ≠ c 32 := hc (19, 32) (by decide)
  have h66 : c 20 ≠ c 21 := hc (20, 21) (by decide)
  have h67 : c 22 ≠ c 33 := hc (22, 33) (by decide)
  have h68 : c 23 ≠ c 26 := hc (23, 26) (by decide)
  have h69 : c 23 ≠ c 33 := hc (23, 33) (by decide)
  have h70 : c 24 ≠ c 27 := hc (24, 27) (by decide)
  have h71 : c 25 ≠ c 33 := hc (25, 33) (by decide)
  have h72 : c 31 ≠ c 33 := hc (31, 33) (by decide)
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
  subst hA
  subst hB
  rcases F3 c29 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h63 rfl | skip
  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h31 rfl | skip
  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h32 rfl | skip
    rcases F3 c30 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h64 rfl | skip
    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h60 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h34 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h50 rfl | skip
        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h67 rfl | skip
        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h59 rfl | skip
        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h51 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h19 rfl | skip
        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h15 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h54 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h57 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h65 rfl | skip
        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h46 rfl | skip
        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h39 rfl | skip
        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h44 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h42 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h66 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h70 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h23 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
      · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h35 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h19 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h59 rfl | skip
        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h67 rfl | skip
        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h15 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h57 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
        rcases F3 c32 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h65 rfl | skip
        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h46 rfl | skip
        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h38 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
        · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
            · rcases F3 c27 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h44 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h42 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h66 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h70 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h23 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
            · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h53 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h10 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h70 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h44 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h54 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h44 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h42 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h66 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
            · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h70 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h23 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
        · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h51 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h54 rfl | skip
          rcases F3 c27 with rfl | rfl | rfl <;> first | exact h55 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h44 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h42 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h66 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
          · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h70 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h23 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h60 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
      rcases F3 c33 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h71 rfl | skip
      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h35 rfl | skip
      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h67 rfl | skip
      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h50 rfl | skip
      rcases F3 c31 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h72 rfl | skip
      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h54 rfl | skip
      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h69 rfl | skip
      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h53 rfl | skip
      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h62 rfl | skip
      rcases F3 c27 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h70 rfl | skip
      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
  · rcases F3 c30 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h64 rfl | skip
    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h60 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h71 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h34 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h50 rfl | exact h67 rfl | skip
      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h60 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h71 rfl | skip
        rcases F3 c31 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h72 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h51 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h50 rfl | skip
        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h59 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
        rcases F3 c26 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h19 rfl | skip
        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h15 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h52 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h57 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h53 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
        rcases F3 c27 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h58 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
    · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h60 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
        rcases F3 c33 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h71 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h34 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h50 rfl | exact h67 rfl | skip
      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h60 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h36 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h34 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h35 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h50 rfl | skip
          rcases F3 c33 with rfl | rfl | rfl <;> first | exact h61 rfl | exact h67 rfl | skip
          rcases F3 c31 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h51 rfl | exact h72 rfl | skip
        · rcases F3 c33 with rfl | rfl | rfl <;> first | exact h61 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h67 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h50 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h59 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h19 rfl | skip
            rcases F3 c31 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
            · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h68 rfl | skip
              · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h15 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h52 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h57 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h53 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h58 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
              · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h57 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
                rcases F3 c32 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h49 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h46 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h38 rfl | skip
                rcases F3 c27 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h58 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h70 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
                rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h23 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h53 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
            · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h52 rfl | exact h54 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
              rcases F3 c23 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h68 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h57 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
              rcases F3 c32 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h49 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h46 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h38 rfl | skip
              rcases F3 c27 with rfl | rfl | rfl <;> first | exact h55 rfl | exact h58 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h70 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h11 rfl | skip
              rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h23 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
          · rcases F3 c31 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h72 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h51 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h50 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h59 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
            rcases F3 c26 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h19 rfl | skip
            rcases F3 c23 with rfl | rfl | rfl <;> first | exact h68 rfl | exact h69 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h15 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h52 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h56 rfl | exact h57 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h47 rfl | exact h48 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h53 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h66 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
            rcases F3 c27 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h58 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h40 rfl | exact h41 rfl | skip
