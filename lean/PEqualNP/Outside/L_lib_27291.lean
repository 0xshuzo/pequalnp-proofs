import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27291

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27291

open PEqualNP.Outside.L_lib_27291 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27291 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 21), (0, 22), (1, 3), (1, 4), (1, 22), (2, 6), (2, 10), (2, 25), (3, 17), (3, 19), (3, 24), (4, 12), (4, 13), (4, 19), (5, 10), (5, 15), (5, 18), (5, 24), (6, 9), (6, 16), (6, 18), (6, 23), (7, 8), (7, 21), (7, 22), (7, 24), (8, 14), (8, 16), (8, 17), (9, 10), (9, 15), (10, 20), (11, 14), (11, 17), (11, 21), (11, 24), (12, 14), (12, 16), (13, 14), (13, 21), (15, 23), (15, 25), (16, 19), (16, 20), (17, 22), (18, 25), (20, 23), (20, 25)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 6 ≠ col 16 := h (6, 16) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 6 = 0 ∧ c 16 = 1 :=
    ⟨fun v => sg (col 6) (col 16) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 4 := hc (0, 4) (by decide)
  have h1 : c 0 ≠ c 21 := hc (0, 21) (by decide)
  have h2 : c 0 ≠ c 22 := hc (0, 22) (by decide)
  have h3 : c 1 ≠ c 3 := hc (1, 3) (by decide)
  have h4 : c 1 ≠ c 4 := hc (1, 4) (by decide)
  have h5 : c 1 ≠ c 22 := hc (1, 22) (by decide)
  have h6 : c 2 ≠ c 6 := hc (2, 6) (by decide)
  have h7 : c 2 ≠ c 10 := hc (2, 10) (by decide)
  have h8 : c 2 ≠ c 25 := hc (2, 25) (by decide)
  have h9 : c 3 ≠ c 17 := hc (3, 17) (by decide)
  have h10 : c 3 ≠ c 19 := hc (3, 19) (by decide)
  have h11 : c 3 ≠ c 24 := hc (3, 24) (by decide)
  have h12 : c 4 ≠ c 12 := hc (4, 12) (by decide)
  have h13 : c 4 ≠ c 13 := hc (4, 13) (by decide)
  have h14 : c 4 ≠ c 19 := hc (4, 19) (by decide)
  have h15 : c 5 ≠ c 10 := hc (5, 10) (by decide)
  have h16 : c 5 ≠ c 15 := hc (5, 15) (by decide)
  have h17 : c 5 ≠ c 18 := hc (5, 18) (by decide)
  have h18 : c 5 ≠ c 24 := hc (5, 24) (by decide)
  have h19 : c 6 ≠ c 9 := hc (6, 9) (by decide)
  have h20 : c 6 ≠ c 16 := hc (6, 16) (by decide)
  have h21 : c 6 ≠ c 18 := hc (6, 18) (by decide)
  have h22 : c 6 ≠ c 23 := hc (6, 23) (by decide)
  have h23 : c 7 ≠ c 8 := hc (7, 8) (by decide)
  have h24 : c 7 ≠ c 21 := hc (7, 21) (by decide)
  have h25 : c 7 ≠ c 22 := hc (7, 22) (by decide)
  have h26 : c 7 ≠ c 24 := hc (7, 24) (by decide)
  have h27 : c 8 ≠ c 14 := hc (8, 14) (by decide)
  have h28 : c 8 ≠ c 16 := hc (8, 16) (by decide)
  have h29 : c 8 ≠ c 17 := hc (8, 17) (by decide)
  have h30 : c 9 ≠ c 10 := hc (9, 10) (by decide)
  have h31 : c 9 ≠ c 15 := hc (9, 15) (by decide)
  have h32 : c 10 ≠ c 20 := hc (10, 20) (by decide)
  have h33 : c 11 ≠ c 14 := hc (11, 14) (by decide)
  have h34 : c 11 ≠ c 17 := hc (11, 17) (by decide)
  have h35 : c 11 ≠ c 21 := hc (11, 21) (by decide)
  have h36 : c 11 ≠ c 24 := hc (11, 24) (by decide)
  have h37 : c 12 ≠ c 14 := hc (12, 14) (by decide)
  have h38 : c 12 ≠ c 16 := hc (12, 16) (by decide)
  have h39 : c 13 ≠ c 14 := hc (13, 14) (by decide)
  have h40 : c 13 ≠ c 21 := hc (13, 21) (by decide)
  have h41 : c 15 ≠ c 23 := hc (15, 23) (by decide)
  have h42 : c 15 ≠ c 25 := hc (15, 25) (by decide)
  have h43 : c 16 ≠ c 19 := hc (16, 19) (by decide)
  have h44 : c 16 ≠ c 20 := hc (16, 20) (by decide)
  have h45 : c 17 ≠ c 22 := hc (17, 22) (by decide)
  have h46 : c 18 ≠ c 25 := hc (18, 25) (by decide)
  have h47 : c 20 ≠ c 23 := hc (20, 23) (by decide)
  have h48 : c 20 ≠ c 25 := hc (20, 25) (by decide)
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
  subst hA
  subst hB
  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
    · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h44 rfl | skip
      rcases F3 c25 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h48 rfl | skip
      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h47 rfl | skip
      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h31 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h21 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
      · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
              · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
      · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
    · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h44 rfl | skip
      rcases F3 c25 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h48 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | skip
      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h42 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h21 rfl | exact h46 rfl | skip
  · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
    · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h48 rfl | skip
      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h47 rfl | skip
      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h42 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h31 rfl | skip
      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h30 rfl | skip
      rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h21 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
      · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
              · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
      · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
              · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
          · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
              rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h46 rfl | skip
      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h44 rfl | skip
      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h32 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h42 rfl | skip
        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | exact h31 rfl | skip
      · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h47 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
        · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | skip
            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                        · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                      · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                        · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                        · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                      · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                      · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                      · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                        · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                        · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                        · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                        · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                      · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                        · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                        · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                      · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
                  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                      · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                      · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                        · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                        · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                      · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                        · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                          rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
          · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h31 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                    · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                      · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                    · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                      · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                    · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h26 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h14 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                  rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h13 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
              · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h18 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                    · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h4 rfl | skip
                      rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                      rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
                    · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | skip
                      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                      · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
                        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h38 rfl | skip
                        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h37 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
                    · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                      rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
                      · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h14 rfl | skip
                        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                      · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h35 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h40 rfl | skip
                    rcases F3 c19 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h4 rfl | exact h5 rfl | skip
                  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h29 rfl | skip
                    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h36 rfl | skip
                    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h33 rfl | skip
                    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h45 rfl | skip
                    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
                    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h38 rfl | skip
                    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h12 rfl | skip
                    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h24 rfl | skip
                    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h39 rfl | exact h40 rfl | skip
        · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h41 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | exact h31 rfl | skip
