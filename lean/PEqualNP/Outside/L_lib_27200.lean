import Mathlib

namespace PEqualNP.Outside.L_lib_27200_aux

private theorem no_four_colors :
    ∀ a b c d : Fin 3, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
  intro a b c d hab hac had hbc hbd hcd
  have ne_values (x y : Fin 3) (h : x ≠ y) : x.val ≠ y.val := fun hxy => h (Fin.ext hxy)
  have h1 := ne_values a b hab
  have h2 := ne_values a c hac
  have h3 := ne_values a d had
  have h4 := ne_values b c hbc
  have h5 := ne_values b d hbd
  have h6 := ne_values c d hcd
  omega

end PEqualNP.Outside.L_lib_27200_aux

open PEqualNP.Outside.L_lib_27200_aux

theorem PEqualNP.Outside.L_lib_27200 :
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 7), (0, 12), (0, 13), (0, 16), (0, 17), (1, 2), (1, 4), (1, 5), (1, 6), (1, 15), (1, 16), (1, 17), (1, 18), (2, 9), (2, 11), (2, 13), (2, 16), (3, 6), (3, 7), (3, 13), (3, 14), (3, 15), (3, 18), (4, 13), (4, 15), (4, 17), (4, 18), (5, 9), (5, 10), (5, 12), (5, 16), (6, 10), (6, 11), (6, 12), (7, 8), (7, 14), (8, 11), (8, 15), (8, 16), (9, 17), (10, 17), (11, 19), (12, 19), (13, 15), (13, 17), (13, 18), (13, 19), (14, 15), (14, 18), (15, 17), (15, 18), (15, 19)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2 := by
  intro E hE
  subst E
  rintro ⟨col, proper⟩
  exact no_four_colors (col 4) (col 13) (col 15) (col 18)
    (proper (4, 13) (by decide))
    (proper (4, 15) (by decide))
    (proper (4, 18) (by decide))
    (proper (13, 15) (by decide))
    (proper (13, 18) (by decide))
    (proper (15, 18) (by decide))
