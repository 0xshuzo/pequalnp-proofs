import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27295

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27295

open PEqualNP.Outside.L_lib_27295 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27295 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 7), (0, 8), (0, 9), (0, 12), (1, 10), (1, 14), (1, 23), (2, 10), (2, 16), (2, 17), (2, 20), (3, 13), (3, 14), (3, 15), (3, 23), (4, 5), (4, 17), (4, 18), (5, 14), (5, 15), (5, 24), (6, 9), (6, 11), (6, 12), (6, 20), (7, 10), (7, 20), (8, 18), (8, 20), (9, 18), (9, 21), (10, 12), (10, 18), (10, 21), (11, 18), (11, 19), (11, 24), (12, 25), (13, 18), (13, 19), (14, 16), (15, 18), (16, 18), (16, 24), (17, 19), (17, 22), (17, 24), (18, 22), (18, 25), (19, 23), (20, 21), (20, 25), (21, 24), (22, 23)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 10 ≠ col 18 := h (10, 18) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 10 = 0 ∧ c 18 = 1 :=
    ⟨fun v => sg (col 10) (col 18) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 7 := hc (0, 7) (by decide)
  have h1 : c 0 ≠ c 8 := hc (0, 8) (by decide)
  have h2 : c 0 ≠ c 9 := hc (0, 9) (by decide)
  have h3 : c 0 ≠ c 12 := hc (0, 12) (by decide)
  have h4 : c 1 ≠ c 10 := hc (1, 10) (by decide)
  have h5 : c 1 ≠ c 14 := hc (1, 14) (by decide)
  have h6 : c 1 ≠ c 23 := hc (1, 23) (by decide)
  have h7 : c 2 ≠ c 10 := hc (2, 10) (by decide)
  have h8 : c 2 ≠ c 16 := hc (2, 16) (by decide)
  have h9 : c 2 ≠ c 17 := hc (2, 17) (by decide)
  have h10 : c 2 ≠ c 20 := hc (2, 20) (by decide)
  have h11 : c 3 ≠ c 13 := hc (3, 13) (by decide)
  have h12 : c 3 ≠ c 14 := hc (3, 14) (by decide)
  have h13 : c 3 ≠ c 15 := hc (3, 15) (by decide)
  have h14 : c 3 ≠ c 23 := hc (3, 23) (by decide)
  have h15 : c 4 ≠ c 5 := hc (4, 5) (by decide)
  have h16 : c 4 ≠ c 17 := hc (4, 17) (by decide)
  have h17 : c 4 ≠ c 18 := hc (4, 18) (by decide)
  have h18 : c 5 ≠ c 14 := hc (5, 14) (by decide)
  have h19 : c 5 ≠ c 15 := hc (5, 15) (by decide)
  have h20 : c 5 ≠ c 24 := hc (5, 24) (by decide)
  have h21 : c 6 ≠ c 9 := hc (6, 9) (by decide)
  have h22 : c 6 ≠ c 11 := hc (6, 11) (by decide)
  have h23 : c 6 ≠ c 12 := hc (6, 12) (by decide)
  have h24 : c 6 ≠ c 20 := hc (6, 20) (by decide)
  have h25 : c 7 ≠ c 10 := hc (7, 10) (by decide)
  have h26 : c 7 ≠ c 20 := hc (7, 20) (by decide)
  have h27 : c 8 ≠ c 18 := hc (8, 18) (by decide)
  have h28 : c 8 ≠ c 20 := hc (8, 20) (by decide)
  have h29 : c 9 ≠ c 18 := hc (9, 18) (by decide)
  have h30 : c 9 ≠ c 21 := hc (9, 21) (by decide)
  have h31 : c 10 ≠ c 12 := hc (10, 12) (by decide)
  have h32 : c 10 ≠ c 18 := hc (10, 18) (by decide)
  have h33 : c 10 ≠ c 21 := hc (10, 21) (by decide)
  have h34 : c 11 ≠ c 18 := hc (11, 18) (by decide)
  have h35 : c 11 ≠ c 19 := hc (11, 19) (by decide)
  have h36 : c 11 ≠ c 24 := hc (11, 24) (by decide)
  have h37 : c 12 ≠ c 25 := hc (12, 25) (by decide)
  have h38 : c 13 ≠ c 18 := hc (13, 18) (by decide)
  have h39 : c 13 ≠ c 19 := hc (13, 19) (by decide)
  have h40 : c 14 ≠ c 16 := hc (14, 16) (by decide)
  have h41 : c 15 ≠ c 18 := hc (15, 18) (by decide)
  have h42 : c 16 ≠ c 18 := hc (16, 18) (by decide)
  have h43 : c 16 ≠ c 24 := hc (16, 24) (by decide)
  have h44 : c 17 ≠ c 19 := hc (17, 19) (by decide)
  have h45 : c 17 ≠ c 22 := hc (17, 22) (by decide)
  have h46 : c 17 ≠ c 24 := hc (17, 24) (by decide)
  have h47 : c 18 ≠ c 22 := hc (18, 22) (by decide)
  have h48 : c 18 ≠ c 25 := hc (18, 25) (by decide)
  have h49 : c 19 ≠ c 23 := hc (19, 23) (by decide)
  have h50 : c 20 ≠ c 21 := hc (20, 21) (by decide)
  have h51 : c 20 ≠ c 25 := hc (20, 25) (by decide)
  have h52 : c 21 ≠ c 24 := hc (21, 24) (by decide)
  have h53 : c 22 ≠ c 23 := hc (22, 23) (by decide)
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
  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h29 rfl | skip
  · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h2 rfl | skip
    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h31 rfl | skip
      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h23 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h25 rfl | skip
      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
      rcases F3 c25 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h48 rfl | exact h51 rfl | skip
    · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h31 rfl | skip
      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h23 rfl | skip
      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h34 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h25 rfl | skip
      rcases F3 c20 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h27 rfl | exact h28 rfl | skip
  · rcases F3 c21 with rfl | rfl | rfl <;> first | exact h30 rfl | exact h33 rfl | skip
    rcases F3 c20 with rfl | rfl | rfl <;> first | exact h50 rfl | skip
    · rcases F3 c6 with rfl | rfl | rfl <;> first | exact h21 rfl | exact h24 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h31 rfl | skip
      rcases F3 c25 with rfl | rfl | rfl <;> first | exact h37 rfl | exact h48 rfl | exact h51 rfl | skip
    · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h10 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
      rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h2 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h27 rfl | exact h28 rfl | skip
