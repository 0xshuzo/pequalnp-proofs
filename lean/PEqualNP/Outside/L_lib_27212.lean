import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27212

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27212

open PEqualNP.Outside.L_lib_27212 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27212 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 3), (0, 11), (0, 13), (0, 16), (1, 5), (1, 7), (1, 9), (1, 10), (2, 7), (2, 8), (2, 11), (2, 14), (2, 18), (2, 19), (3, 5), (3, 10), (3, 17), (3, 20), (4, 7), (4, 9), (4, 17), (4, 20), (5, 18), (5, 19), (6, 12), (6, 13), (6, 16), (7, 18), (8, 12), (8, 16), (8, 19), (9, 15), (10, 15), (11, 12), (11, 14), (12, 16), (12, 20), (13, 16), (14, 16), (15, 17), (16, 19), (18, 19), (19, 20)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 16 ≠ col 19 := h (16, 19) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 16 = 0 ∧ c 19 = 1 :=
    ⟨fun v => sg (col 16) (col 19) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 3 := hc (0, 3) (by decide)
  have h1 : c 0 ≠ c 11 := hc (0, 11) (by decide)
  have h2 : c 0 ≠ c 13 := hc (0, 13) (by decide)
  have h3 : c 0 ≠ c 16 := hc (0, 16) (by decide)
  have h4 : c 1 ≠ c 5 := hc (1, 5) (by decide)
  have h5 : c 1 ≠ c 7 := hc (1, 7) (by decide)
  have h6 : c 1 ≠ c 9 := hc (1, 9) (by decide)
  have h7 : c 1 ≠ c 10 := hc (1, 10) (by decide)
  have h8 : c 2 ≠ c 7 := hc (2, 7) (by decide)
  have h9 : c 2 ≠ c 8 := hc (2, 8) (by decide)
  have h10 : c 2 ≠ c 11 := hc (2, 11) (by decide)
  have h11 : c 2 ≠ c 14 := hc (2, 14) (by decide)
  have h12 : c 2 ≠ c 18 := hc (2, 18) (by decide)
  have h13 : c 2 ≠ c 19 := hc (2, 19) (by decide)
  have h14 : c 3 ≠ c 5 := hc (3, 5) (by decide)
  have h15 : c 3 ≠ c 10 := hc (3, 10) (by decide)
  have h16 : c 3 ≠ c 17 := hc (3, 17) (by decide)
  have h17 : c 3 ≠ c 20 := hc (3, 20) (by decide)
  have h18 : c 4 ≠ c 7 := hc (4, 7) (by decide)
  have h19 : c 4 ≠ c 9 := hc (4, 9) (by decide)
  have h20 : c 4 ≠ c 17 := hc (4, 17) (by decide)
  have h21 : c 4 ≠ c 20 := hc (4, 20) (by decide)
  have h22 : c 5 ≠ c 18 := hc (5, 18) (by decide)
  have h23 : c 5 ≠ c 19 := hc (5, 19) (by decide)
  have h24 : c 6 ≠ c 12 := hc (6, 12) (by decide)
  have h25 : c 6 ≠ c 13 := hc (6, 13) (by decide)
  have h26 : c 6 ≠ c 16 := hc (6, 16) (by decide)
  have h27 : c 7 ≠ c 18 := hc (7, 18) (by decide)
  have h28 : c 8 ≠ c 12 := hc (8, 12) (by decide)
  have h29 : c 8 ≠ c 16 := hc (8, 16) (by decide)
  have h30 : c 8 ≠ c 19 := hc (8, 19) (by decide)
  have h31 : c 9 ≠ c 15 := hc (9, 15) (by decide)
  have h32 : c 10 ≠ c 15 := hc (10, 15) (by decide)
  have h33 : c 11 ≠ c 12 := hc (11, 12) (by decide)
  have h34 : c 11 ≠ c 14 := hc (11, 14) (by decide)
  have h35 : c 12 ≠ c 16 := hc (12, 16) (by decide)
  have h36 : c 12 ≠ c 20 := hc (12, 20) (by decide)
  have h37 : c 13 ≠ c 16 := hc (13, 16) (by decide)
  have h38 : c 14 ≠ c 16 := hc (14, 16) (by decide)
  have h39 : c 15 ≠ c 17 := hc (15, 17) (by decide)
  have h40 : c 16 ≠ c 19 := hc (16, 19) (by decide)
  have h41 : c 18 ≠ c 19 := hc (18, 19) (by decide)
  have h42 : c 19 ≠ c 20 := hc (19, 20) (by decide)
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
  subst hA
  subst hB
  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h29 rfl | exact h30 rfl | skip
  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h13 rfl | skip
  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h28 rfl | exact h35 rfl | skip
  rcases F3 c11 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h33 rfl | skip
  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h34 rfl | skip
  rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h3 rfl | skip
  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h41 rfl | skip
  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h23 rfl | skip
  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h14 rfl | skip
  rcases F3 c20 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h36 rfl | skip
  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h27 rfl | skip
  rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h21 rfl | skip
  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h26 rfl | skip
  rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h25 rfl | exact h37 rfl | skip
