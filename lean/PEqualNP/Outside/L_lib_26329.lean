import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26329

private theorem impossible :
    ∀ a f : Fin 3, a ≠ f →
    ∀ g : Fin 3, a ≠ g → f ≠ g →
    ∀ b : Fin 3, b ≠ f → b ≠ g →
    ∀ d : Fin 3, b ≠ d → d ≠ f →
    ∀ e : Fin 3, b ≠ e → d ≠ e →
    ∀ j : Fin 3, a ≠ j → f ≠ j →
    ∀ h : Fin 3, a ≠ h → h ≠ j →
    ∀ i : Fin 3, e ≠ i → i ≠ j →
    ∀ c : Fin 3, c ≠ d → c ≠ h → c ≠ i → False := by
  decide +kernel

end PEqualNP.Outside.L_lib_26329

theorem PEqualNP.Outside.L_lib_26329 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 5), (0, 6), (0, 7), (0, 9), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (3, 5), (4, 8), (5, 6), (5, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  rintro E rfl ⟨col, proper⟩
  exact L_lib_26329.impossible (col 0) (col 5) (proper (0, 5) (by decide))
    (col 6) (proper (0, 6) (by decide)) (proper (5, 6) (by decide))
    (col 1) (proper (1, 5) (by decide)) (proper (1, 6) (by decide))
    (col 3) (proper (1, 3) (by decide)) (proper (3, 5) (by decide))
    (col 4) (proper (1, 4) (by decide)) (proper (3, 4) (by decide))
    (col 9) (proper (0, 9) (by decide)) (proper (5, 9) (by decide))
    (col 7) (proper (0, 7) (by decide)) (proper (7, 9) (by decide))
    (col 8) (proper (4, 8) (by decide)) (proper (8, 9) (by decide))
    (col 2) (proper (2, 3) (by decide)) (proper (2, 7) (by decide))
    (proper (2, 8) (by decide))
