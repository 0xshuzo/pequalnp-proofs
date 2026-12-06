import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26283

theorem F3 (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x; decide

def sg (x y z : Fin 3) : Fin 3 := if z = x then 0 else if z = y then 1 else 2

theorem sg_inj : ∀ x y : Fin 3, x ≠ y → ∀ a b : Fin 3, sg x y a = sg x y b → a = b := by decide

theorem sg_x : ∀ x y : Fin 3, sg x y x = 0 := by decide

theorem sg_y : ∀ x y : Fin 3, x ≠ y → sg x y y = 1 := by decide

end PEqualNP.Outside.L_lib_26283

open PEqualNP.Outside.L_lib_26283 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_26283 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 1), (0, 4), (0, 5), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 8), (2, 4), (2, 9), (3, 6), (3, 8), (4, 6), (4, 9), (5, 7), (5, 9), (6, 7)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  rintro ⟨col, h⟩
  have hne : col 0 ≠ col 1 := h (0, 1) (by subst hE; decide)
  obtain ⟨c, hc, hA, hB⟩ : ∃ c : ℕ → Fin 3, (∀ e ∈ E, c e.1 ≠ c e.2) ∧ c 0 = 0 ∧ c 1 = 1 :=
    ⟨fun v => sg (col 0) (col 1) (col v), fun e he heq => h e he (sg_inj _ _ hne _ _ heq), sg_x _ _, sg_y _ _ hne⟩
  subst hE
  clear h hne
  have h0 : c 0 ≠ c 1 := hc (0, 1) (by decide)
  have h1 : c 0 ≠ c 4 := hc (0, 4) (by decide)
  have h2 : c 0 ≠ c 5 := hc (0, 5) (by decide)
  have h3 : c 0 ≠ c 7 := hc (0, 7) (by decide)
  have h4 : c 0 ≠ c 8 := hc (0, 8) (by decide)
  have h5 : c 1 ≠ c 2 := hc (1, 2) (by decide)
  have h6 : c 1 ≠ c 3 := hc (1, 3) (by decide)
  have h7 : c 1 ≠ c 4 := hc (1, 4) (by decide)
  have h8 : c 1 ≠ c 8 := hc (1, 8) (by decide)
  have h9 : c 2 ≠ c 4 := hc (2, 4) (by decide)
  have h10 : c 2 ≠ c 9 := hc (2, 9) (by decide)
  have h11 : c 3 ≠ c 6 := hc (3, 6) (by decide)
  have h12 : c 3 ≠ c 8 := hc (3, 8) (by decide)
  have h13 : c 4 ≠ c 6 := hc (4, 6) (by decide)
  have h14 : c 4 ≠ c 9 := hc (4, 9) (by decide)
  have h15 : c 5 ≠ c 7 := hc (5, 7) (by decide)
  have h16 : c 5 ≠ c 9 := hc (5, 9) (by decide)
  have h17 : c 6 ≠ c 7 := hc (6, 7) (by decide)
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
  subst hA
  subst hB
  rcases F3 c4 with rfl | rfl | rfl <;> first | exact h1 rfl | exact h7 rfl | skip
  rcases F3 c2 with rfl | rfl | rfl <;> first | exact h5 rfl | exact h9 rfl | skip
  rcases F3 c8 with rfl | rfl | rfl <;> first | exact h4 rfl | exact h8 rfl | skip
  rcases F3 c3 with rfl | rfl | rfl <;> first | exact h6 rfl | exact h12 rfl | skip
  rcases F3 c6 with rfl | rfl | rfl <;> first | exact h11 rfl | exact h13 rfl | skip
  rcases F3 c7 with rfl | rfl | rfl <;> first | exact h3 rfl | exact h17 rfl | skip
  rcases F3 c5 with rfl | rfl | rfl <;> first | exact h2 rfl | exact h15 rfl | skip
  rcases F3 c9 with rfl | rfl | rfl <;> first | exact h10 rfl | exact h14 rfl | exact h16 rfl | skip
