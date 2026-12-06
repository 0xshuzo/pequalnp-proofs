import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27283

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27283

open PEqualNP.Outside.L_lib_27283 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27283 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 6), (0, 8), (0, 10), (0, 17), (0, 22), (1, 7), (1, 11), (1, 13), (1, 19), (1, 20), (1, 23), (2, 7), (2, 9), (2, 12), (2, 24), (3, 4), (3, 9), (3, 17), (3, 21), (3, 22), (4, 10), (4, 18), (4, 19), (5, 11), (5, 23), (5, 24), (6, 19), (6, 24), (7, 9), (7, 21), (8, 23), (8, 24), (9, 10), (9, 13), (9, 14), (9, 16), (9, 23), (10, 14), (10, 15), (11, 15), (11, 18), (12, 13), (12, 15), (12, 16), (12, 20), (13, 17), (13, 22), (14, 21), (14, 24), (15, 21), (15, 24), (16, 19), (16, 24), (17, 19), (18, 20), (18, 21), (18, 22), (19, 20), (22, 23)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 3 ≠ col 9 := h (3, 9) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 3 = 0 ∧ c 9 = 1 :=
    ⟨fun v => sg (col 3) (col 9) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 4 := hc (0, 4) (by decide)
  have h1 : c 0 ≠ c 6 := hc (0, 6) (by decide)
  have h2 : c 0 ≠ c 8 := hc (0, 8) (by decide)
  have h3 : c 0 ≠ c 10 := hc (0, 10) (by decide)
  have h4 : c 0 ≠ c 17 := hc (0, 17) (by decide)
  have h5 : c 0 ≠ c 22 := hc (0, 22) (by decide)
  have h6 : c 1 ≠ c 7 := hc (1, 7) (by decide)
  have h7 : c 1 ≠ c 11 := hc (1, 11) (by decide)
  have h8 : c 1 ≠ c 13 := hc (1, 13) (by decide)
  have h9 : c 1 ≠ c 19 := hc (1, 19) (by decide)
  have h10 : c 1 ≠ c 20 := hc (1, 20) (by decide)
  have h11 : c 1 ≠ c 23 := hc (1, 23) (by decide)
  have h12 : c 2 ≠ c 7 := hc (2, 7) (by decide)
  have h13 : c 2 ≠ c 9 := hc (2, 9) (by decide)
  have h14 : c 2 ≠ c 12 := hc (2, 12) (by decide)
  have h15 : c 2 ≠ c 24 := hc (2, 24) (by decide)
  have h16 : c 3 ≠ c 4 := hc (3, 4) (by decide)
  have h17 : c 3 ≠ c 9 := hc (3, 9) (by decide)
  have h18 : c 3 ≠ c 17 := hc (3, 17) (by decide)
  have h19 : c 3 ≠ c 21 := hc (3, 21) (by decide)
  have h20 : c 3 ≠ c 22 := hc (3, 22) (by decide)
  have h21 : c 4 ≠ c 10 := hc (4, 10) (by decide)
  have h22 : c 4 ≠ c 18 := hc (4, 18) (by decide)
  have h23 : c 4 ≠ c 19 := hc (4, 19) (by decide)
  have h24 : c 5 ≠ c 11 := hc (5, 11) (by decide)
  have h25 : c 5 ≠ c 23 := hc (5, 23) (by decide)
  have h26 : c 5 ≠ c 24 := hc (5, 24) (by decide)
  have h27 : c 6 ≠ c 19 := hc (6, 19) (by decide)
  have h28 : c 6 ≠ c 24 := hc (6, 24) (by decide)
  have h29 : c 7 ≠ c 9 := hc (7, 9) (by decide)
  have h30 : c 7 ≠ c 21 := hc (7, 21) (by decide)
  have h31 : c 8 ≠ c 23 := hc (8, 23) (by decide)
  have h32 : c 8 ≠ c 24 := hc (8, 24) (by decide)
  have h33 : c 9 ≠ c 10 := hc (9, 10) (by decide)
  have h34 : c 9 ≠ c 13 := hc (9, 13) (by decide)
  have h35 : c 9 ≠ c 14 := hc (9, 14) (by decide)
  have h36 : c 9 ≠ c 16 := hc (9, 16) (by decide)
  have h37 : c 9 ≠ c 23 := hc (9, 23) (by decide)
  have h38 : c 10 ≠ c 14 := hc (10, 14) (by decide)
  have h39 : c 10 ≠ c 15 := hc (10, 15) (by decide)
  have h40 : c 11 ≠ c 15 := hc (11, 15) (by decide)
  have h41 : c 11 ≠ c 18 := hc (11, 18) (by decide)
  have h42 : c 12 ≠ c 13 := hc (12, 13) (by decide)
  have h43 : c 12 ≠ c 15 := hc (12, 15) (by decide)
  have h44 : c 12 ≠ c 16 := hc (12, 16) (by decide)
  have h45 : c 12 ≠ c 20 := hc (12, 20) (by decide)
  have h46 : c 13 ≠ c 17 := hc (13, 17) (by decide)
  have h47 : c 13 ≠ c 22 := hc (13, 22) (by decide)
  have h48 : c 14 ≠ c 21 := hc (14, 21) (by decide)
  have h49 : c 14 ≠ c 24 := hc (14, 24) (by decide)
  have h50 : c 15 ≠ c 21 := hc (15, 21) (by decide)
  have h51 : c 15 ≠ c 24 := hc (15, 24) (by decide)
  have h52 : c 16 ≠ c 19 := hc (16, 19) (by decide)
  have h53 : c 16 ≠ c 24 := hc (16, 24) (by decide)
  have h54 : c 17 ≠ c 19 := hc (17, 19) (by decide)
  have h55 : c 18 ≠ c 20 := hc (18, 20) (by decide)
  have h56 : c 18 ≠ c 21 := hc (18, 21) (by decide)
  have h57 : c 18 ≠ c 22 := hc (18, 22) (by decide)
  have h58 : c 19 ≠ c 20 := hc (19, 20) (by decide)
  have h59 : c 22 ≠ c 23 := hc (22, 23) (by decide)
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
  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
  · rcases F3 c19 with rfl | rfl | rfl <;> first | exact h23 rfl | skip
    · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h52 rfl | skip
      rcases F3 c10 with rfl | rfl | rfl <;> first | exact h21 rfl | skip
      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h3 rfl | skip
        rcases F3 c17 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h18 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h20 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h38 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h48 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h50 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h27 rfl | skip
        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h49 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h29 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h32 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h42 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h8 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h45 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h55 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h40 rfl | exact h41 rfl | skip
        · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h58 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h55 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h10 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h40 rfl | exact h41 rfl | skip
      · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h3 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h38 rfl | skip
        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h53 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h51 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h44 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h58 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h10 rfl | skip
        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h55 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h40 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h25 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h31 rfl | exact h32 rfl | skip
    · rcases F3 c16 with rfl | rfl | rfl <;> first | exact h36 rfl | exact h52 rfl | skip
      rcases F3 c17 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h54 rfl | skip
      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h21 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h38 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h27 rfl | skip
        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h49 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
        rcases F3 c7 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h29 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h30 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h50 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h32 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
        · rcases F3 c20 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h58 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h10 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h55 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h40 rfl | exact h41 rfl | skip
        · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h42 rfl | skip
          rcases F3 c1 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h8 rfl | skip
          rcases F3 c20 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h45 rfl | skip
          rcases F3 c18 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h55 rfl | skip
          rcases F3 c11 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h40 rfl | exact h41 rfl | skip
      · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h21 rfl | skip
        rcases F3 c22 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h20 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h38 rfl | skip
        rcases F3 c24 with rfl | rfl | rfl <;> first | exact h49 rfl | exact h53 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h28 rfl | skip
        rcases F3 c15 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h51 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h48 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h43 rfl | exact h44 rfl | skip
        rcases F3 c20 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h58 rfl | skip
        rcases F3 c18 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h55 rfl | skip
        rcases F3 c1 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h10 rfl | skip
        rcases F3 c11 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h40 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h25 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h31 rfl | exact h32 rfl | skip
  · rcases F3 c10 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h33 rfl | skip
    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h3 rfl | skip
    rcases F3 c22 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h20 rfl | skip
    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h47 rfl | skip
    rcases F3 c17 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h18 rfl | skip
    rcases F3 c23 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h59 rfl | skip
    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h35 rfl | exact h38 rfl | skip
    rcases F3 c21 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h48 rfl | skip
    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h56 rfl | skip
    rcases F3 c15 with rfl | rfl | rfl <;> first | exact h39 rfl | exact h50 rfl | skip
    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h42 rfl | exact h43 rfl | skip
    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h40 rfl | exact h41 rfl | skip
    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h45 rfl | exact h55 rfl | skip
