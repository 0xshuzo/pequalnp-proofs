import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27177

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27177

open PEqualNP.Outside.L_lib_27177 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27177 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 4), (0, 5), (0, 11), (0, 13), (1, 2), (1, 4), (1, 13), (2, 8), (2, 16), (3, 8), (3, 10), (3, 16), (3, 17), (4, 8), (5, 6), (5, 16), (5, 17), (6, 7), (6, 12), (7, 14), (7, 18), (8, 11), (9, 12), (9, 14), (9, 15), (9, 18), (10, 11), (10, 15), (10, 17), (11, 15), (12, 14), (12, 15), (13, 16), (15, 17), (15, 18)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 9 ≠ col 15 := h (9, 15) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 9 = 0 ∧ c 15 = 1 :=
    ⟨fun v => sg (col 9) (col 15) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 4 := hc (0, 4) (by decide)
  have h1 : c 0 ≠ c 5 := hc (0, 5) (by decide)
  have h2 : c 0 ≠ c 11 := hc (0, 11) (by decide)
  have h3 : c 0 ≠ c 13 := hc (0, 13) (by decide)
  have h4 : c 1 ≠ c 2 := hc (1, 2) (by decide)
  have h5 : c 1 ≠ c 4 := hc (1, 4) (by decide)
  have h6 : c 1 ≠ c 13 := hc (1, 13) (by decide)
  have h7 : c 2 ≠ c 8 := hc (2, 8) (by decide)
  have h8 : c 2 ≠ c 16 := hc (2, 16) (by decide)
  have h9 : c 3 ≠ c 8 := hc (3, 8) (by decide)
  have h10 : c 3 ≠ c 10 := hc (3, 10) (by decide)
  have h11 : c 3 ≠ c 16 := hc (3, 16) (by decide)
  have h12 : c 3 ≠ c 17 := hc (3, 17) (by decide)
  have h13 : c 4 ≠ c 8 := hc (4, 8) (by decide)
  have h14 : c 5 ≠ c 6 := hc (5, 6) (by decide)
  have h15 : c 5 ≠ c 16 := hc (5, 16) (by decide)
  have h16 : c 5 ≠ c 17 := hc (5, 17) (by decide)
  have h17 : c 6 ≠ c 7 := hc (6, 7) (by decide)
  have h18 : c 6 ≠ c 12 := hc (6, 12) (by decide)
  have h19 : c 7 ≠ c 14 := hc (7, 14) (by decide)
  have h20 : c 7 ≠ c 18 := hc (7, 18) (by decide)
  have h21 : c 8 ≠ c 11 := hc (8, 11) (by decide)
  have h22 : c 9 ≠ c 12 := hc (9, 12) (by decide)
  have h23 : c 9 ≠ c 14 := hc (9, 14) (by decide)
  have h24 : c 9 ≠ c 15 := hc (9, 15) (by decide)
  have h25 : c 9 ≠ c 18 := hc (9, 18) (by decide)
  have h26 : c 10 ≠ c 11 := hc (10, 11) (by decide)
  have h27 : c 10 ≠ c 15 := hc (10, 15) (by decide)
  have h28 : c 10 ≠ c 17 := hc (10, 17) (by decide)
  have h29 : c 11 ≠ c 15 := hc (11, 15) (by decide)
  have h30 : c 12 ≠ c 14 := hc (12, 14) (by decide)
  have h31 : c 12 ≠ c 15 := hc (12, 15) (by decide)
  have h32 : c 13 ≠ c 16 := hc (13, 16) (by decide)
  have h33 : c 15 ≠ c 17 := hc (15, 17) (by decide)
  have h34 : c 15 ≠ c 18 := hc (15, 18) (by decide)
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
  rcases F3 c12 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h31 rfl | skip
  rcases F3 c14 with rfl | rfl | rfl <;> first | exact h23 rfl | exact h30 rfl | skip
  rcases F3 c18 with rfl | rfl | rfl <;> first | exact h25 rfl | exact h34 rfl | skip
  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h20 rfl | skip
  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h17 rfl | exact h18 rfl | skip
  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h14 rfl | skip
  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h33 rfl | skip
    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h12 rfl | skip
    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h21 rfl | skip
    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h15 rfl | skip
    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h13 rfl | skip
    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | exact h32 rfl | skip
  · rcases F3 c17 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h33 rfl | skip
    rcases F3 c10 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h28 rfl | skip
    rcases F3 c3 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h12 rfl | skip
    rcases F3 c11 with rfl | rfl | rfl <;> first | exact h26 rfl | exact h29 rfl | skip
    rcases F3 c0 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h2 rfl | skip
    rcases F3 c8 with rfl | rfl | rfl <;> first | exact h9 rfl | exact h21 rfl | skip
    rcases F3 c16 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h15 rfl | skip
    rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
    rcases F3 c4 with rfl | rfl | rfl <;> first | exact h0 rfl | exact h13 rfl | skip
    rcases F3 c1 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h5 rfl | skip
    rcases F3 c13 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h6 rfl | exact h32 rfl | skip
