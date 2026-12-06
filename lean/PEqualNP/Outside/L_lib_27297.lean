import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27297

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27297

open PEqualNP.Outside.L_lib_27297 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27297 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 4), (0, 5), (0, 16), (0, 19), (1, 2), (1, 13), (1, 15), (2, 18), (2, 22), (2, 23), (3, 8), (3, 18), (3, 22), (3, 25), (4, 16), (4, 18), (4, 20), (4, 25), (5, 6), (5, 10), (5, 11), (5, 14), (5, 24), (6, 15), (6, 16), (6, 25), (7, 15), (7, 19), (7, 22), (8, 9), (8, 16), (8, 17), (8, 20), (9, 14), (9, 18), (9, 20), (9, 24), (10, 16), (10, 17), (11, 23), (11, 25), (12, 13), (12, 19), (12, 20), (12, 21), (12, 22), (12, 23), (13, 23), (14, 22), (15, 21), (15, 22), (17, 18), (17, 24), (18, 21), (18, 25), (19, 21), (20, 22), (21, 23)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 12 ≠ col 22 := h (12, 22) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 12 = 0 ∧ c 22 = 1 :=
    ⟨fun v => sg (col 12) (col 22) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 2 := hc (0, 2) (by decide)
  have h1 : c 0 ≠ c 4 := hc (0, 4) (by decide)
  have h2 : c 0 ≠ c 5 := hc (0, 5) (by decide)
  have h3 : c 0 ≠ c 16 := hc (0, 16) (by decide)
  have h4 : c 0 ≠ c 19 := hc (0, 19) (by decide)
  have h5 : c 1 ≠ c 2 := hc (1, 2) (by decide)
  have h6 : c 1 ≠ c 13 := hc (1, 13) (by decide)
  have h7 : c 1 ≠ c 15 := hc (1, 15) (by decide)
  have h8 : c 2 ≠ c 18 := hc (2, 18) (by decide)
  have h9 : c 2 ≠ c 22 := hc (2, 22) (by decide)
  have h10 : c 2 ≠ c 23 := hc (2, 23) (by decide)
  have h11 : c 3 ≠ c 8 := hc (3, 8) (by decide)
  have h12 : c 3 ≠ c 18 := hc (3, 18) (by decide)
  have h13 : c 3 ≠ c 22 := hc (3, 22) (by decide)
  have h14 : c 3 ≠ c 25 := hc (3, 25) (by decide)
  have h15 : c 4 ≠ c 16 := hc (4, 16) (by decide)
  have h16 : c 4 ≠ c 18 := hc (4, 18) (by decide)
  have h17 : c 4 ≠ c 20 := hc (4, 20) (by decide)
  have h18 : c 4 ≠ c 25 := hc (4, 25) (by decide)
  have h19 : c 5 ≠ c 6 := hc (5, 6) (by decide)
  have h20 : c 5 ≠ c 10 := hc (5, 10) (by decide)
  have h21 : c 5 ≠ c 11 := hc (5, 11) (by decide)
  have h22 : c 5 ≠ c 14 := hc (5, 14) (by decide)
  have h23 : c 5 ≠ c 24 := hc (5, 24) (by decide)
  have h24 : c 6 ≠ c 15 := hc (6, 15) (by decide)
  have h25 : c 6 ≠ c 16 := hc (6, 16) (by decide)
  have h26 : c 6 ≠ c 25 := hc (6, 25) (by decide)
  have h27 : c 7 ≠ c 15 := hc (7, 15) (by decide)
  have h28 : c 7 ≠ c 19 := hc (7, 19) (by decide)
  have h29 : c 7 ≠ c 22 := hc (7, 22) (by decide)
  have h30 : c 8 ≠ c 9 := hc (8, 9) (by decide)
  have h31 : c 8 ≠ c 16 := hc (8, 16) (by decide)
  have h32 : c 8 ≠ c 17 := hc (8, 17) (by decide)
  have h33 : c 8 ≠ c 20 := hc (8, 20) (by decide)
  have h34 : c 9 ≠ c 14 := hc (9, 14) (by decide)
  have h35 : c 9 ≠ c 18 := hc (9, 18) (by decide)
  have h36 : c 9 ≠ c 20 := hc (9, 20) (by decide)
  have h37 : c 9 ≠ c 24 := hc (9, 24) (by decide)
  have h38 : c 10 ≠ c 16 := hc (10, 16) (by decide)
  have h39 : c 10 ≠ c 17 := hc (10, 17) (by decide)
  have h40 : c 11 ≠ c 23 := hc (11, 23) (by decide)
  have h41 : c 11 ≠ c 25 := hc (11, 25) (by decide)
  have h42 : c 12 ≠ c 13 := hc (12, 13) (by decide)
  have h43 : c 12 ≠ c 19 := hc (12, 19) (by decide)
  have h44 : c 12 ≠ c 20 := hc (12, 20) (by decide)
  have h45 : c 12 ≠ c 21 := hc (12, 21) (by decide)
  have h46 : c 12 ≠ c 22 := hc (12, 22) (by decide)
  have h47 : c 12 ≠ c 23 := hc (12, 23) (by decide)
  have h48 : c 13 ≠ c 23 := hc (13, 23) (by decide)
  have h49 : c 14 ≠ c 22 := hc (14, 22) (by decide)
  have h50 : c 15 ≠ c 21 := hc (15, 21) (by decide)
  have h51 : c 15 ≠ c 22 := hc (15, 22) (by decide)
  have h52 : c 17 ≠ c 18 := hc (17, 18) (by decide)
  have h53 : c 17 ≠ c 24 := hc (17, 24) (by decide)
  have h54 : c 18 ≠ c 21 := hc (18, 21) (by decide)
  have h55 : c 18 ≠ c 25 := hc (18, 25) (by decide)
  have h56 : c 19 ≠ c 21 := hc (19, 21) (by decide)
  have h57 : c 20 ≠ c 22 := hc (20, 22) (by decide)
  have h58 : c 21 ≠ c 23 := hc (21, 23) (by decide)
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
  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h44 rfl | exact h57 rfl | skip
  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h33 rfl | skip
  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h36 rfl | skip
    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
    rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h35 rfl | skip
    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
    rcases F3 c25 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h18 rfl | exact h55 rfl | skip
  · rcases F3 c9 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h36 rfl | skip
    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h34 rfl | exact h49 rfl | skip
    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h11 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
      · rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h55 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h31 rfl | skip
        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h3 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h22 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h25 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h54 rfl | skip
        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h43 rfl | exact h56 rfl | skip
      · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
        rcases F3 c21 with rfl | rfl | rfl <;> first | exact h45 rfl | exact h54 rfl | skip
        rcases F3 c23 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h58 rfl | skip
        rcases F3 c25 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h55 rfl | skip
        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h18 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h15 rfl | exact h31 rfl | skip
        rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h3 rfl | skip
        rcases F3 c19 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h43 rfl | skip
        rcases F3 c5 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h22 rfl | skip
        rcases F3 c6 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h25 rfl | exact h26 rfl | skip
    · rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h35 rfl | skip
      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
      rcases F3 c25 with rfl | rfl | rfl <;> first | exact h14 rfl | exact h18 rfl | exact h55 rfl | skip
