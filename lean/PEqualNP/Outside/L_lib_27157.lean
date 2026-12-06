import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_27157

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_27157

open PEqualNP.Outside.L_lib_27157 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_27157 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 6), (0, 8), (0, 13), (0, 15), (1, 3), (1, 4), (1, 11), (2, 9), (2, 12), (2, 14), (2, 16), (3, 5), (3, 6), (3, 12), (3, 13), (3, 16), (4, 5), (4, 9), (4, 16), (5, 11), (5, 14), (5, 15), (6, 7), (6, 10), (7, 12), (7, 14), (7, 15), (8, 9), (8, 10), (8, 11), (8, 14), (9, 15), (11, 13)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 3 ≠ col 5 := h (3, 5) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 3 = 0 ∧ c 5 = 1 :=
    ⟨fun v => sg (col 3) (col 5) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 6 := hc (0, 6) (by decide)
  have h1 : c 0 ≠ c 8 := hc (0, 8) (by decide)
  have h2 : c 0 ≠ c 13 := hc (0, 13) (by decide)
  have h3 : c 0 ≠ c 15 := hc (0, 15) (by decide)
  have h4 : c 1 ≠ c 3 := hc (1, 3) (by decide)
  have h5 : c 1 ≠ c 4 := hc (1, 4) (by decide)
  have h6 : c 1 ≠ c 11 := hc (1, 11) (by decide)
  have h7 : c 2 ≠ c 9 := hc (2, 9) (by decide)
  have h8 : c 2 ≠ c 12 := hc (2, 12) (by decide)
  have h9 : c 2 ≠ c 14 := hc (2, 14) (by decide)
  have h10 : c 2 ≠ c 16 := hc (2, 16) (by decide)
  have h11 : c 3 ≠ c 5 := hc (3, 5) (by decide)
  have h12 : c 3 ≠ c 6 := hc (3, 6) (by decide)
  have h13 : c 3 ≠ c 12 := hc (3, 12) (by decide)
  have h14 : c 3 ≠ c 13 := hc (3, 13) (by decide)
  have h15 : c 3 ≠ c 16 := hc (3, 16) (by decide)
  have h16 : c 4 ≠ c 5 := hc (4, 5) (by decide)
  have h17 : c 4 ≠ c 9 := hc (4, 9) (by decide)
  have h18 : c 4 ≠ c 16 := hc (4, 16) (by decide)
  have h19 : c 5 ≠ c 11 := hc (5, 11) (by decide)
  have h20 : c 5 ≠ c 14 := hc (5, 14) (by decide)
  have h21 : c 5 ≠ c 15 := hc (5, 15) (by decide)
  have h22 : c 6 ≠ c 7 := hc (6, 7) (by decide)
  have h23 : c 6 ≠ c 10 := hc (6, 10) (by decide)
  have h24 : c 7 ≠ c 12 := hc (7, 12) (by decide)
  have h25 : c 7 ≠ c 14 := hc (7, 14) (by decide)
  have h26 : c 7 ≠ c 15 := hc (7, 15) (by decide)
  have h27 : c 8 ≠ c 9 := hc (8, 9) (by decide)
  have h28 : c 8 ≠ c 10 := hc (8, 10) (by decide)
  have h29 : c 8 ≠ c 11 := hc (8, 11) (by decide)
  have h30 : c 8 ≠ c 14 := hc (8, 14) (by decide)
  have h31 : c 9 ≠ c 15 := hc (9, 15) (by decide)
  have h32 : c 11 ≠ c 13 := hc (11, 13) (by decide)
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
  subst hA
  subst hB
  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h12 rfl | skip
  · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h21 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h26 rfl | skip
      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h25 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h31 rfl | skip
      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h9 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h13 rfl | skip
      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h15 rfl | exact h18 rfl | skip
    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h21 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h26 rfl | skip
      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h25 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h31 rfl | skip
      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h9 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h13 rfl | exact h24 rfl | skip
  · rcases F3 c0 with rfl | rfl | rfl <;> first | exact h0 rfl | skip
    · rcases F3 c15 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h21 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | skip
      · rcases F3 c14 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h25 rfl | skip
        rcases F3 c8 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
        rcases F3 c9 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h31 rfl | skip
        rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h9 rfl | skip
        rcases F3 c12 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h13 rfl | skip
        rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
        rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h15 rfl | exact h18 rfl | skip
      · rcases F3 c12 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h24 rfl | skip
        rcases F3 c14 with rfl | rfl | rfl <;> first | exact h20 rfl | skip
        · rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h31 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h15 rfl | exact h18 rfl | skip
        · rcases F3 c8 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h30 rfl | skip
          rcases F3 c9 with rfl | rfl | rfl <;> first | exact h27 rfl | exact h31 rfl | skip
          rcases F3 c2 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h8 rfl | skip
          rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
          rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h15 rfl | exact h18 rfl | skip
    · rcases F3 c13 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h14 rfl | skip
      rcases F3 c11 with rfl | rfl | rfl <;> first | exact h19 rfl | exact h32 rfl | skip
      rcases F3 c8 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h29 rfl | skip
      rcases F3 c14 with rfl | rfl | rfl <;> first | exact h20 rfl | exact h30 rfl | skip
      rcases F3 c7 with rfl | rfl | rfl <;> first | exact h22 rfl | exact h25 rfl | skip
      rcases F3 c12 with rfl | rfl | rfl <;> first | exact h13 rfl | exact h24 rfl | skip
      rcases F3 c2 with rfl | rfl | rfl <;> first | exact h8 rfl | exact h9 rfl | skip
      rcases F3 c9 with rfl | rfl | rfl <;> first | exact h7 rfl | exact h27 rfl | skip
      rcases F3 c15 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h31 rfl | skip
      rcases F3 c4 with rfl | rfl | rfl <;> first | exact h16 rfl | exact h17 rfl | skip
      rcases F3 c16 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h15 rfl | exact h18 rfl | skip
