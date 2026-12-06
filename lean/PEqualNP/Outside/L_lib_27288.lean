import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27288

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27288

open PEqualNP.Outside.L_lib_27288 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27288 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 12), (0, 23), (1, 5), (1, 16), (1, 20), (2, 5), (2, 9), (2, 15), (2, 20), (2, 25), (3, 8), (3, 13), (3, 18), (3, 24), (4, 7), (4, 11), (4, 23), (5, 25), (6, 10), (6, 11), (6, 21), (7, 8), (7, 12), (7, 18), (8, 23), (9, 23), (9, 25), (10, 17), (10, 23), (11, 12), (11, 19), (12, 22), (13, 14), (13, 16), (13, 17), (14, 21), (14, 23), (15, 20), (15, 25), (16, 18), (16, 25), (17, 21), (17, 24), (18, 22), (19, 21), (19, 23), (22, 23), (23, 24)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 0 ≠ col 23 := h (0, 23) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 0 = 0 ∧ c 23 = 1 :=
    ⟨fun v => sg (col 0) (col 23) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 6 := hc (0, 6) (by decide)
  have h1 : c 0 ≠ c 12 := hc (0, 12) (by decide)
  have h2 : c 0 ≠ c 23 := hc (0, 23) (by decide)
  have h3 : c 1 ≠ c 5 := hc (1, 5) (by decide)
  have h4 : c 1 ≠ c 16 := hc (1, 16) (by decide)
  have h5 : c 1 ≠ c 20 := hc (1, 20) (by decide)
  have h6 : c 2 ≠ c 5 := hc (2, 5) (by decide)
  have h7 : c 2 ≠ c 9 := hc (2, 9) (by decide)
  have h8 : c 2 ≠ c 15 := hc (2, 15) (by decide)
  have h9 : c 2 ≠ c 20 := hc (2, 20) (by decide)
  have h10 : c 2 ≠ c 25 := hc (2, 25) (by decide)
  have h11 : c 3 ≠ c 8 := hc (3, 8) (by decide)
  have h12 : c 3 ≠ c 13 := hc (3, 13) (by decide)
  have h13 : c 3 ≠ c 18 := hc (3, 18) (by decide)
  have h14 : c 3 ≠ c 24 := hc (3, 24) (by decide)
  have h15 : c 4 ≠ c 7 := hc (4, 7) (by decide)
  have h16 : c 4 ≠ c 11 := hc (4, 11) (by decide)
  have h17 : c 4 ≠ c 23 := hc (4, 23) (by decide)
  have h18 : c 5 ≠ c 25 := hc (5, 25) (by decide)
  have h19 : c 6 ≠ c 10 := hc (6, 10) (by decide)
  have h20 : c 6 ≠ c 11 := hc (6, 11) (by decide)
  have h21 : c 6 ≠ c 21 := hc (6, 21) (by decide)
  have h22 : c 7 ≠ c 8 := hc (7, 8) (by decide)
  have h23 : c 7 ≠ c 12 := hc (7, 12) (by decide)
  have h24 : c 7 ≠ c 18 := hc (7, 18) (by decide)
  have h25 : c 8 ≠ c 23 := hc (8, 23) (by decide)
  have h26 : c 9 ≠ c 23 := hc (9, 23) (by decide)
  have h27 : c 9 ≠ c 25 := hc (9, 25) (by decide)
  have h28 : c 10 ≠ c 17 := hc (10, 17) (by decide)
  have h29 : c 10 ≠ c 23 := hc (10, 23) (by decide)
  have h30 : c 11 ≠ c 12 := hc (11, 12) (by decide)
  have h31 : c 11 ≠ c 19 := hc (11, 19) (by decide)
  have h32 : c 12 ≠ c 22 := hc (12, 22) (by decide)
  have h33 : c 13 ≠ c 14 := hc (13, 14) (by decide)
  have h34 : c 13 ≠ c 16 := hc (13, 16) (by decide)
  have h35 : c 13 ≠ c 17 := hc (13, 17) (by decide)
  have h36 : c 14 ≠ c 21 := hc (14, 21) (by decide)
  have h37 : c 14 ≠ c 23 := hc (14, 23) (by decide)
  have h38 : c 15 ≠ c 20 := hc (15, 20) (by decide)
  have h39 : c 15 ≠ c 25 := hc (15, 25) (by decide)
  have h40 : c 16 ≠ c 18 := hc (16, 18) (by decide)
  have h41 : c 16 ≠ c 25 := hc (16, 25) (by decide)
  have h42 : c 17 ≠ c 21 := hc (17, 21) (by decide)
  have h43 : c 17 ≠ c 24 := hc (17, 24) (by decide)
  have h44 : c 18 ≠ c 22 := hc (18, 22) (by decide)
  have h45 : c 19 ≠ c 21 := hc (19, 21) (by decide)
  have h46 : c 19 ≠ c 23 := hc (19, 23) (by decide)
  have h47 : c 22 ≠ c 23 := hc (22, 23) (by decide)
  have h48 : c 23 ≠ c 24 := hc (23, 24) (by decide)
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
  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
  · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h27 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h18 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h39 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h38 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h41 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h40 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h47 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h30 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h45 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h40 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h30 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h45 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h36 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h27 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h18 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h39 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h38 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h41 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h40 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h47 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h30 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
            · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h45 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
            · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h40 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h24 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h30 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h45 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h36 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h27 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h18 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h39 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h38 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h41 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h48 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h43 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h19 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h42 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h36 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h31 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | exact h17 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
            · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h19 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h31 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | exact h17 rfl | skip
            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h42 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h31 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | exact h17 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h40 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h47 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h30 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h45 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h45 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
          · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h30 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h45 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h27 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h18 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h39 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h38 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h41 rfl | skip
        rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h48 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
          · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h43 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h19 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h42 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h36 rfl | skip
            rcases F3 c19 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h31 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | exact h17 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
            · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h29 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h19 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h31 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | exact h17 rfl | skip
            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h42 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h46 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h31 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
              rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h16 rfl | exact h17 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h40 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h37 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h47 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
          · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h17 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h30 rfl | skip
              rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h45 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h45 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
          · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h23 rfl | skip
            rcases F3 c4 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h30 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
              rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
            · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
              · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h45 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h21 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h20 rfl | skip
                rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h36 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
                rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h28 rfl | exact h29 rfl | skip
  · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h17 rfl | skip
    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h27 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h18 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h39 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h38 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h41 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h20 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h45 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h34 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h12 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h20 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h40 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h44 rfl | exact h47 rfl | skip
      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h27 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h18 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h39 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h38 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h41 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h20 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h45 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h33 rfl | exact h34 rfl | skip
          rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h12 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h20 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h40 rfl | skip
          rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h44 rfl | exact h47 rfl | skip
    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | skip
      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h27 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h18 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h39 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h38 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h41 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h20 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h45 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h40 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h33 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h47 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h24 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h33 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h29 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h40 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h35 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h47 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h24 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h35 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
          · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h47 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h24 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h35 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
      · rcases F3 c25 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h27 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h18 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h39 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h38 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h5 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h41 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
        · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h20 rfl | skip
          rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h45 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h37 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h40 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h33 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h47 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h24 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h33 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h42 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
        · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h29 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
          · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h46 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | skip
            · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h23 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h40 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h35 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
            · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h47 rfl | skip
              rcases F3 c18 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h24 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
              rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h35 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
          · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h47 rfl | skip
            rcases F3 c18 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h44 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h24 rfl | skip
            rcases F3 c8 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
            rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h34 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h35 rfl | skip
            rcases F3 c24 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h43 rfl | exact h48 rfl | skip
