import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27175

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27175

open PEqualNP.Outside.L_lib_27175 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27175 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 11), (0, 12), (0, 16), (1, 3), (1, 11), (1, 12), (1, 13), (2, 4), (2, 15), (3, 7), (3, 11), (3, 13), (4, 5), (4, 16), (5, 10), (5, 14), (6, 8), (6, 9), (6, 14), (7, 10), (7, 13), (7, 15), (8, 15), (8, 18), (9, 14), (9, 17), (9, 18), (10, 12), (10, 16), (11, 15), (12, 13), (14, 17), (15, 17), (17, 18)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 7 ≠ col 15 := h (7, 15) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 7 = 0 ∧ c 15 = 1 :=
    ⟨fun v => sg (col 7) (col 15) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 2 := hc (0, 2) (by decide)
  have h1 : c 0 ≠ c 11 := hc (0, 11) (by decide)
  have h2 : c 0 ≠ c 12 := hc (0, 12) (by decide)
  have h3 : c 0 ≠ c 16 := hc (0, 16) (by decide)
  have h4 : c 1 ≠ c 3 := hc (1, 3) (by decide)
  have h5 : c 1 ≠ c 11 := hc (1, 11) (by decide)
  have h6 : c 1 ≠ c 12 := hc (1, 12) (by decide)
  have h7 : c 1 ≠ c 13 := hc (1, 13) (by decide)
  have h8 : c 2 ≠ c 4 := hc (2, 4) (by decide)
  have h9 : c 2 ≠ c 15 := hc (2, 15) (by decide)
  have h10 : c 3 ≠ c 7 := hc (3, 7) (by decide)
  have h11 : c 3 ≠ c 11 := hc (3, 11) (by decide)
  have h12 : c 3 ≠ c 13 := hc (3, 13) (by decide)
  have h13 : c 4 ≠ c 5 := hc (4, 5) (by decide)
  have h14 : c 4 ≠ c 16 := hc (4, 16) (by decide)
  have h15 : c 5 ≠ c 10 := hc (5, 10) (by decide)
  have h16 : c 5 ≠ c 14 := hc (5, 14) (by decide)
  have h17 : c 6 ≠ c 8 := hc (6, 8) (by decide)
  have h18 : c 6 ≠ c 9 := hc (6, 9) (by decide)
  have h19 : c 6 ≠ c 14 := hc (6, 14) (by decide)
  have h20 : c 7 ≠ c 10 := hc (7, 10) (by decide)
  have h21 : c 7 ≠ c 13 := hc (7, 13) (by decide)
  have h22 : c 7 ≠ c 15 := hc (7, 15) (by decide)
  have h23 : c 8 ≠ c 15 := hc (8, 15) (by decide)
  have h24 : c 8 ≠ c 18 := hc (8, 18) (by decide)
  have h25 : c 9 ≠ c 14 := hc (9, 14) (by decide)
  have h26 : c 9 ≠ c 17 := hc (9, 17) (by decide)
  have h27 : c 9 ≠ c 18 := hc (9, 18) (by decide)
  have h28 : c 10 ≠ c 12 := hc (10, 12) (by decide)
  have h29 : c 10 ≠ c 16 := hc (10, 16) (by decide)
  have h30 : c 11 ≠ c 15 := hc (11, 15) (by decide)
  have h31 : c 12 ≠ c 13 := hc (12, 13) (by decide)
  have h32 : c 14 ≠ c 17 := hc (14, 17) (by decide)
  have h33 : c 15 ≠ c 17 := hc (15, 17) (by decide)
  have h34 : c 17 ≠ c 18 := hc (17, 18) (by decide)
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
  subst hA
  subst hB
  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h10 rfl | skip
  · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h12 rfl | exact h21 rfl | skip
    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h7 rfl | skip
    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h11 rfl | skip
    rcases F3 c12 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h31 rfl | skip
    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h28 rfl | skip
    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h9 rfl | skip
    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h29 rfl | skip
    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h14 rfl | skip
    rcases F3 c5 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h15 rfl | skip
    rcases F3 c14 with rfl | rfl | rfl <;> first | exact h16 rfl | skip
    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h33 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h23 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | exact h34 rfl | skip
    · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h32 rfl | exact h33 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h26 rfl | skip
      rcases F3 c6 with rfl | rfl | rfl <;> first | exact h18 rfl | exact h19 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h23 rfl | skip
      rcases F3 c18 with rfl | rfl | rfl <;> first | exact h24 rfl | exact h27 rfl | exact h34 rfl | skip
  · rcases F3 c11 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h30 rfl | skip
    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h12 rfl | exact h21 rfl | skip
