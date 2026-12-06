import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27269

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27269

open PEqualNP.Outside.L_lib_27269 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27269 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 15), (0, 19), (1, 4), (1, 14), (1, 21), (2, 6), (2, 7), (2, 14), (3, 5), (3, 10), (3, 12), (3, 22), (4, 5), (4, 10), (4, 16), (5, 11), (5, 15), (6, 8), (6, 17), (6, 18), (7, 8), (7, 9), (7, 24), (8, 12), (8, 22), (9, 11), (9, 14), (10, 21), (10, 23), (11, 16), (11, 24), (12, 15), (12, 18), (13, 18), (13, 20), (14, 16), (14, 17), (15, 19), (15, 23), (15, 24), (17, 21), (18, 20), (18, 21), (18, 23), (22, 23), (22, 24)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 5 ≠ col 15 := h (5, 15) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 5 = 0 ∧ c 15 = 1 :=
    ⟨fun v => sg (col 5) (col 15) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 15 := hc (0, 15) (by decide)
  have h1 : c 0 ≠ c 19 := hc (0, 19) (by decide)
  have h2 : c 1 ≠ c 4 := hc (1, 4) (by decide)
  have h3 : c 1 ≠ c 14 := hc (1, 14) (by decide)
  have h4 : c 1 ≠ c 21 := hc (1, 21) (by decide)
  have h5 : c 2 ≠ c 6 := hc (2, 6) (by decide)
  have h6 : c 2 ≠ c 7 := hc (2, 7) (by decide)
  have h7 : c 2 ≠ c 14 := hc (2, 14) (by decide)
  have h8 : c 3 ≠ c 5 := hc (3, 5) (by decide)
  have h9 : c 3 ≠ c 10 := hc (3, 10) (by decide)
  have h10 : c 3 ≠ c 12 := hc (3, 12) (by decide)
  have h11 : c 3 ≠ c 22 := hc (3, 22) (by decide)
  have h12 : c 4 ≠ c 5 := hc (4, 5) (by decide)
  have h13 : c 4 ≠ c 10 := hc (4, 10) (by decide)
  have h14 : c 4 ≠ c 16 := hc (4, 16) (by decide)
  have h15 : c 5 ≠ c 11 := hc (5, 11) (by decide)
  have h16 : c 5 ≠ c 15 := hc (5, 15) (by decide)
  have h17 : c 6 ≠ c 8 := hc (6, 8) (by decide)
  have h18 : c 6 ≠ c 17 := hc (6, 17) (by decide)
  have h19 : c 6 ≠ c 18 := hc (6, 18) (by decide)
  have h20 : c 7 ≠ c 8 := hc (7, 8) (by decide)
  have h21 : c 7 ≠ c 9 := hc (7, 9) (by decide)
  have h22 : c 7 ≠ c 24 := hc (7, 24) (by decide)
  have h23 : c 8 ≠ c 12 := hc (8, 12) (by decide)
  have h24 : c 8 ≠ c 22 := hc (8, 22) (by decide)
  have h25 : c 9 ≠ c 11 := hc (9, 11) (by decide)
  have h26 : c 9 ≠ c 14 := hc (9, 14) (by decide)
  have h27 : c 10 ≠ c 21 := hc (10, 21) (by decide)
  have h28 : c 10 ≠ c 23 := hc (10, 23) (by decide)
  have h29 : c 11 ≠ c 16 := hc (11, 16) (by decide)
  have h30 : c 11 ≠ c 24 := hc (11, 24) (by decide)
  have h31 : c 12 ≠ c 15 := hc (12, 15) (by decide)
  have h32 : c 12 ≠ c 18 := hc (12, 18) (by decide)
  have h33 : c 13 ≠ c 18 := hc (13, 18) (by decide)
  have h34 : c 13 ≠ c 20 := hc (13, 20) (by decide)
  have h35 : c 14 ≠ c 16 := hc (14, 16) (by decide)
  have h36 : c 14 ≠ c 17 := hc (14, 17) (by decide)
  have h37 : c 15 ≠ c 19 := hc (15, 19) (by decide)
  have h38 : c 15 ≠ c 23 := hc (15, 23) (by decide)
  have h39 : c 15 ≠ c 24 := hc (15, 24) (by decide)
  have h40 : c 17 ≠ c 21 := hc (17, 21) (by decide)
  have h41 : c 18 ≠ c 20 := hc (18, 20) (by decide)
  have h42 : c 18 ≠ c 21 := hc (18, 21) (by decide)
  have h43 : c 18 ≠ c 23 := hc (18, 23) (by decide)
  have h44 : c 22 ≠ c 23 := hc (22, 23) (by decide)
  have h45 : c 22 ≠ c 24 := hc (22, 24) (by decide)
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
  subst hA
  subst hB
  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h13 rfl | skip
    · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h38 rfl | skip
      rcases F3 c3 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
      · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h44 rfl | skip
        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h45 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
        · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h43 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h26 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h36 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h35 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
        · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h35 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h27 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
          · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h26 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
      · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h31 rfl | skip
        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h43 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h45 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h26 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h36 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h35 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
        · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h36 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h39 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
    · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h38 rfl | skip
      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h44 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h45 rfl | skip
      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | skip
      · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
        · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | skip
          · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h26 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h26 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h35 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h27 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
        · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h43 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h36 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h35 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h26 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
      · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
        · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | skip
          · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h35 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h26 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h35 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h27 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
        · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h43 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h35 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h40 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h23 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h21 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | exact h7 rfl | skip
  · rcases F3 c3 with rfl | rfl | rfl <;> first | exact h8 rfl | skip
    · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h13 rfl | skip
      rcases F3 c23 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h38 rfl | skip
      rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h44 rfl | skip
      rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h45 rfl | skip
      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
      · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h43 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
        · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h35 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
        · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
          rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h36 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
          rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
      · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h35 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h32 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h42 rfl | skip
        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h31 rfl | skip
      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h9 rfl | skip
      · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h38 rfl | skip
        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h43 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
        · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h45 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h35 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
            rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h36 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
        · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
          rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
          rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
          · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h36 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h26 rfl | skip
            rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h25 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | exact h35 rfl | skip
          · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
            rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
            rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h36 rfl | skip
            rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
            rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
            rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
      · rcases F3 c23 with rfl | rfl | rfl <;> first | exact h28 rfl | skip
        · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h44 rfl | skip
          rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | skip
          · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
            rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
            · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h7 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h26 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h25 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | exact h35 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h35 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h36 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h26 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h25 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | exact h35 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h36 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
          · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h42 rfl | skip
            rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
            rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | skip
            · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h7 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h26 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h25 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | exact h35 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h35 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
            · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h36 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h35 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h29 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h39 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h22 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
        · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h43 rfl | skip
          rcases F3 c21 with rfl | rfl | rfl <;> first | exact h27 rfl | skip
          · rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h4 rfl | skip
            rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h45 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
              rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h35 rfl | skip
              rcases F3 c9 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
              rcases F3 c7 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h22 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h23 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
              rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | exact h7 rfl | skip
            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h7 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h26 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h25 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | exact h35 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h35 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
          · rcases F3 c22 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
            · rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h45 rfl | skip
              rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
              rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
              rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h35 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h7 rfl | skip
                rcases F3 c6 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h17 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h36 rfl | exact h40 rfl | skip
              · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
                rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h36 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
            · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h24 rfl | skip
              rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h19 rfl | skip
              rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h40 rfl | skip
              rcases F3 c24 with rfl | rfl | rfl <;> first | exact h39 rfl | skip
              · rcases F3 c7 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h22 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h6 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h36 rfl | skip
                rcases F3 c1 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h3 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h26 rfl | skip
                rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h25 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | exact h35 rfl | skip
              · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h30 rfl | skip
                rcases F3 c16 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h29 rfl | skip
                rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h36 rfl | skip
                rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h7 rfl | skip
                rcases F3 c7 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h20 rfl | skip
                rcases F3 c9 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h25 rfl | exact h26 rfl | skip
