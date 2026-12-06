import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27261

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27261

open PEqualNP.Outside.L_lib_27261 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27261 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 11), (0, 15), (0, 19), (0, 22), (1, 3), (1, 19), (1, 22), (1, 23), (2, 8), (2, 14), (2, 23), (3, 16), (3, 23), (4, 7), (4, 8), (4, 13), (5, 10), (5, 13), (5, 14), (5, 17), (6, 16), (6, 19), (6, 20), (7, 12), (7, 18), (7, 23), (8, 10), (8, 11), (8, 17), (8, 18), (8, 21), (9, 14), (9, 17), (9, 18), (9, 23), (10, 12), (11, 12), (12, 13), (13, 21), (14, 21), (15, 20), (15, 22), (16, 19), (19, 20)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 0 ≠ col 1 := h (0, 1) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 0 = 0 ∧ c 1 = 1 :=
    ⟨fun v => sg (col 0) (col 1) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 1 := hc (0, 1) (by decide)
  have h1 : c 0 ≠ c 11 := hc (0, 11) (by decide)
  have h2 : c 0 ≠ c 15 := hc (0, 15) (by decide)
  have h3 : c 0 ≠ c 19 := hc (0, 19) (by decide)
  have h4 : c 0 ≠ c 22 := hc (0, 22) (by decide)
  have h5 : c 1 ≠ c 3 := hc (1, 3) (by decide)
  have h6 : c 1 ≠ c 19 := hc (1, 19) (by decide)
  have h7 : c 1 ≠ c 22 := hc (1, 22) (by decide)
  have h8 : c 1 ≠ c 23 := hc (1, 23) (by decide)
  have h9 : c 2 ≠ c 8 := hc (2, 8) (by decide)
  have h10 : c 2 ≠ c 14 := hc (2, 14) (by decide)
  have h11 : c 2 ≠ c 23 := hc (2, 23) (by decide)
  have h12 : c 3 ≠ c 16 := hc (3, 16) (by decide)
  have h13 : c 3 ≠ c 23 := hc (3, 23) (by decide)
  have h14 : c 4 ≠ c 7 := hc (4, 7) (by decide)
  have h15 : c 4 ≠ c 8 := hc (4, 8) (by decide)
  have h16 : c 4 ≠ c 13 := hc (4, 13) (by decide)
  have h17 : c 5 ≠ c 10 := hc (5, 10) (by decide)
  have h18 : c 5 ≠ c 13 := hc (5, 13) (by decide)
  have h19 : c 5 ≠ c 14 := hc (5, 14) (by decide)
  have h20 : c 5 ≠ c 17 := hc (5, 17) (by decide)
  have h21 : c 6 ≠ c 16 := hc (6, 16) (by decide)
  have h22 : c 6 ≠ c 19 := hc (6, 19) (by decide)
  have h23 : c 6 ≠ c 20 := hc (6, 20) (by decide)
  have h24 : c 7 ≠ c 12 := hc (7, 12) (by decide)
  have h25 : c 7 ≠ c 18 := hc (7, 18) (by decide)
  have h26 : c 7 ≠ c 23 := hc (7, 23) (by decide)
  have h27 : c 8 ≠ c 10 := hc (8, 10) (by decide)
  have h28 : c 8 ≠ c 11 := hc (8, 11) (by decide)
  have h29 : c 8 ≠ c 17 := hc (8, 17) (by decide)
  have h30 : c 8 ≠ c 18 := hc (8, 18) (by decide)
  have h31 : c 8 ≠ c 21 := hc (8, 21) (by decide)
  have h32 : c 9 ≠ c 14 := hc (9, 14) (by decide)
  have h33 : c 9 ≠ c 17 := hc (9, 17) (by decide)
  have h34 : c 9 ≠ c 18 := hc (9, 18) (by decide)
  have h35 : c 9 ≠ c 23 := hc (9, 23) (by decide)
  have h36 : c 10 ≠ c 12 := hc (10, 12) (by decide)
  have h37 : c 11 ≠ c 12 := hc (11, 12) (by decide)
  have h38 : c 12 ≠ c 13 := hc (12, 13) (by decide)
  have h39 : c 13 ≠ c 21 := hc (13, 21) (by decide)
  have h40 : c 14 ≠ c 21 := hc (14, 21) (by decide)
  have h41 : c 15 ≠ c 20 := hc (15, 20) (by decide)
  have h42 : c 15 ≠ c 22 := hc (15, 22) (by decide)
  have h43 : c 16 ≠ c 19 := hc (16, 19) (by decide)
  have h44 : c 19 ≠ c 20 := hc (19, 20) (by decide)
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
  subst hA
  subst hB
  rcases F3 c19 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | skip
  rcases F3 c22 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h7 rfl | skip
  rcases F3 c15 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h42 rfl | skip
  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h41 rfl | exact h44 rfl | skip
  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
  rcases F3 c16 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h43 rfl | skip
  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h12 rfl | skip
  rcases F3 c23 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h13 rfl | skip
  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h26 rfl | skip
  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h32 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h37 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h36 rfl | skip
          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h38 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h15 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h33 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h36 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h20 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h18 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h19 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
          · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h38 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h20 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h19 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
        · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h15 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h33 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
            · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h18 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h38 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h27 rfl | exact h36 rfl | skip
            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h40 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h39 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h38 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h27 rfl | exact h36 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h32 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h18 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h38 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h27 rfl | exact h36 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h32 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h37 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h36 rfl | skip
          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h38 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
      · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h37 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h36 rfl | skip
        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h33 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h20 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h19 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h38 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
      · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h32 rfl | skip
        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h15 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h40 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h39 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h38 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h27 rfl | exact h36 rfl | skip
  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h35 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
      · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h32 rfl | skip
        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h15 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h40 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h39 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h38 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h27 rfl | exact h36 rfl | skip
      · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h37 rfl | skip
        rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h36 rfl | skip
        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h33 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h20 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h19 rfl | skip
        rcases F3 c13 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h38 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h25 rfl | skip
      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h15 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h33 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | skip
          · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h36 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h20 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h18 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h19 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
          · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h38 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h20 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h19 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h32 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h37 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h36 rfl | skip
          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h38 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h30 rfl | skip
        · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h15 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h33 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h32 rfl | skip
            rcases F3 c5 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
            rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h18 rfl | skip
            rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h38 rfl | skip
            rcases F3 c10 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h27 rfl | exact h36 rfl | skip
          · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
            · rcases F3 c5 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h18 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h38 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h27 rfl | exact h36 rfl | skip
            · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h40 rfl | skip
              rcases F3 c13 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h39 rfl | skip
              rcases F3 c5 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
              rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h38 rfl | skip
              rcases F3 c10 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h27 rfl | exact h36 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h11 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h32 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
          rcases F3 c12 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h37 rfl | skip
          rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h36 rfl | skip
          rcases F3 c5 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
          rcases F3 c13 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h38 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h31 rfl | exact h39 rfl | exact h40 rfl | skip
