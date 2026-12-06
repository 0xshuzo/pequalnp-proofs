import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27290

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27290

open PEqualNP.Outside.L_lib_27290 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27290 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 7), (0, 14), (0, 17), (1, 12), (1, 15), (1, 20), (1, 24), (2, 6), (2, 12), (2, 14), (3, 6), (3, 18), (4, 6), (4, 14), (4, 17), (5, 15), (5, 18), (5, 22), (5, 24), (6, 7), (6, 8), (6, 11), (6, 20), (6, 21), (6, 22), (6, 24), (7, 19), (8, 10), (8, 13), (8, 23), (8, 25), (9, 10), (9, 12), (9, 15), (10, 25), (11, 15), (11, 18), (12, 19), (13, 16), (13, 21), (13, 23), (13, 25), (14, 19), (16, 21), (16, 23), (17, 18), (17, 22), (19, 20)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 6 ≠ col 8 := h (6, 8) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 6 = 0 ∧ c 8 = 1 :=
    ⟨fun v => sg (col 6) (col 8) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 3 := hc (0, 3) (by decide)
  have h1 : c 0 ≠ c 7 := hc (0, 7) (by decide)
  have h2 : c 0 ≠ c 14 := hc (0, 14) (by decide)
  have h3 : c 0 ≠ c 17 := hc (0, 17) (by decide)
  have h4 : c 1 ≠ c 12 := hc (1, 12) (by decide)
  have h5 : c 1 ≠ c 15 := hc (1, 15) (by decide)
  have h6 : c 1 ≠ c 20 := hc (1, 20) (by decide)
  have h7 : c 1 ≠ c 24 := hc (1, 24) (by decide)
  have h8 : c 2 ≠ c 6 := hc (2, 6) (by decide)
  have h9 : c 2 ≠ c 12 := hc (2, 12) (by decide)
  have h10 : c 2 ≠ c 14 := hc (2, 14) (by decide)
  have h11 : c 3 ≠ c 6 := hc (3, 6) (by decide)
  have h12 : c 3 ≠ c 18 := hc (3, 18) (by decide)
  have h13 : c 4 ≠ c 6 := hc (4, 6) (by decide)
  have h14 : c 4 ≠ c 14 := hc (4, 14) (by decide)
  have h15 : c 4 ≠ c 17 := hc (4, 17) (by decide)
  have h16 : c 5 ≠ c 15 := hc (5, 15) (by decide)
  have h17 : c 5 ≠ c 18 := hc (5, 18) (by decide)
  have h18 : c 5 ≠ c 22 := hc (5, 22) (by decide)
  have h19 : c 5 ≠ c 24 := hc (5, 24) (by decide)
  have h20 : c 6 ≠ c 7 := hc (6, 7) (by decide)
  have h21 : c 6 ≠ c 8 := hc (6, 8) (by decide)
  have h22 : c 6 ≠ c 11 := hc (6, 11) (by decide)
  have h23 : c 6 ≠ c 20 := hc (6, 20) (by decide)
  have h24 : c 6 ≠ c 21 := hc (6, 21) (by decide)
  have h25 : c 6 ≠ c 22 := hc (6, 22) (by decide)
  have h26 : c 6 ≠ c 24 := hc (6, 24) (by decide)
  have h27 : c 7 ≠ c 19 := hc (7, 19) (by decide)
  have h28 : c 8 ≠ c 10 := hc (8, 10) (by decide)
  have h29 : c 8 ≠ c 13 := hc (8, 13) (by decide)
  have h30 : c 8 ≠ c 23 := hc (8, 23) (by decide)
  have h31 : c 8 ≠ c 25 := hc (8, 25) (by decide)
  have h32 : c 9 ≠ c 10 := hc (9, 10) (by decide)
  have h33 : c 9 ≠ c 12 := hc (9, 12) (by decide)
  have h34 : c 9 ≠ c 15 := hc (9, 15) (by decide)
  have h35 : c 10 ≠ c 25 := hc (10, 25) (by decide)
  have h36 : c 11 ≠ c 15 := hc (11, 15) (by decide)
  have h37 : c 11 ≠ c 18 := hc (11, 18) (by decide)
  have h38 : c 12 ≠ c 19 := hc (12, 19) (by decide)
  have h39 : c 13 ≠ c 16 := hc (13, 16) (by decide)
  have h40 : c 13 ≠ c 21 := hc (13, 21) (by decide)
  have h41 : c 13 ≠ c 23 := hc (13, 23) (by decide)
  have h42 : c 13 ≠ c 25 := hc (13, 25) (by decide)
  have h43 : c 14 ≠ c 19 := hc (14, 19) (by decide)
  have h44 : c 16 ≠ c 21 := hc (16, 21) (by decide)
  have h45 : c 16 ≠ c 23 := hc (16, 23) (by decide)
  have h46 : c 17 ≠ c 18 := hc (17, 18) (by decide)
  have h47 : c 17 ≠ c 22 := hc (17, 22) (by decide)
  have h48 : c 19 ≠ c 20 := hc (19, 20) (by decide)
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
  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h29 rfl | skip
  · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h41 rfl | skip
    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h45 rfl | skip
    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h44 rfl | skip
    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h42 rfl | skip
    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h35 rfl | skip
    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h32 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
          · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
              · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h17 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h47 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h16 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | exact h37 rfl | skip
              · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h17 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
          · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h34 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
          · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h34 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h47 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h47 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h3 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
            · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h17 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h33 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
        · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h34 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
              · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h19 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
        · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
          · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h47 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h20 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h47 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h47 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h3 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h37 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h12 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | exact h15 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h10 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | exact h15 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h47 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h43 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h20 rfl | exact h27 rfl | skip
              · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h12 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h46 rfl | skip
                · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h3 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h10 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h20 rfl | exact h27 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h20 rfl | exact h27 rfl | skip
    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h32 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
          · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
            · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h17 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
          · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h34 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h47 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h47 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h3 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
        · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
          · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h34 rfl | skip
            rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
            rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
          · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
              rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
              · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h17 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
            · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h47 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h16 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | exact h37 rfl | skip
              · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
                · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h17 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
                · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
      · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h33 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | skip
        · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h34 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | skip
          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h19 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
                · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
                · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                  rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h48 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
              · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h37 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
                rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
            · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h15 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h46 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
              rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | exact h47 rfl | skip
        · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h23 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
          rcases F3 c15 with rfl | rfl | rfl <;> first | exact h5 rfl | skip
          · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h19 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
            · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h47 rfl | skip
              rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h20 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
              · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h47 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
              · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h47 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h3 rfl | skip
                rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h46 rfl | skip
                rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h11 rfl | exact h12 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h36 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
            · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h37 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h12 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | skip
              · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h43 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | exact h15 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h27 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h1 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h10 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h46 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h14 rfl | exact h15 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h25 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h17 rfl | skip
              · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h46 rfl | exact h47 rfl | skip
                rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h43 rfl | skip
                rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h20 rfl | exact h27 rfl | skip
              · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h12 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h46 rfl | skip
                · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h3 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h10 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h20 rfl | exact h27 rfl | skip
                · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
                  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | skip
                  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
                  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h38 rfl | exact h43 rfl | skip
                  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h20 rfl | exact h27 rfl | skip
  · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h40 rfl | skip
    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h44 rfl | skip
    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h41 rfl | exact h45 rfl | skip
