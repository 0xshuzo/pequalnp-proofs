import Mathlib
import PEqualNP.Defs

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_26267 : (∀ (E : List (ℕ × ℕ)),
  E = [(0, 2), (0, 5), (0, 7), (1, 4), (1, 5), (1, 6), (1, 8), (2, 3), (2, 4), (2, 5), (2, 9), (3, 4), (3, 8), (3, 9), (6, 7), (6, 9), (7, 9), (8, 9)] →
  ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2) := by
  intro E hE
  subst hE
  rintro ⟨col, hcol⟩
  have tri' : ∀ x y z w : Fin 3, x = y ∨ x = z ∨ y = z ∨ w = x ∨ w = y ∨ w = z := by decide
  have tri : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w = x ∨ w = y ∨ w = z := by
    intro x y z w hxy hxz hyz
    rcases tri' x y z w with h | h | h | h | h | h
    · exact (hxy h).elim
    · exact (hxz h).elim
    · exact (hyz h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have forced : ∀ x y z w : Fin 3, x ≠ y → x ≠ z → y ≠ z → w ≠ y → w ≠ z → w = x := by
    intro x y z w hxy hxz hyz hwy hwz
    rcases tri x y z w hxy hxz hyz with h | h | h
    · exact h
    · exact (hwy h).elim
    · exact (hwz h).elim
  have D02 : col 0 ≠ col 2 := hcol (0, 2) (by decide)
  have D05 : col 0 ≠ col 5 := hcol (0, 5) (by decide)
  have D07 : col 0 ≠ col 7 := hcol (0, 7) (by decide)
  have D14 : col 1 ≠ col 4 := hcol (1, 4) (by decide)
  have D15 : col 1 ≠ col 5 := hcol (1, 5) (by decide)
  have D16 : col 1 ≠ col 6 := hcol (1, 6) (by decide)
  have D18 : col 1 ≠ col 8 := hcol (1, 8) (by decide)
  have D23 : col 2 ≠ col 3 := hcol (2, 3) (by decide)
  have D24 : col 2 ≠ col 4 := hcol (2, 4) (by decide)
  have D25 : col 2 ≠ col 5 := hcol (2, 5) (by decide)
  have D29 : col 2 ≠ col 9 := hcol (2, 9) (by decide)
  have D34 : col 3 ≠ col 4 := hcol (3, 4) (by decide)
  have D38 : col 3 ≠ col 8 := hcol (3, 8) (by decide)
  have D39 : col 3 ≠ col 9 := hcol (3, 9) (by decide)
  have D67 : col 6 ≠ col 7 := hcol (6, 7) (by decide)
  have D69 : col 6 ≠ col 9 := hcol (6, 9) (by decide)
  have D79 : col 7 ≠ col 9 := hcol (7, 9) (by decide)
  have D89 : col 8 ≠ col 9 := hcol (8, 9) (by decide)
  rcases tri (col 0) (col 2) (col 5) (col 3) D02 D05 D25 with h3 | h3 | h3
  · rw [h3] at D34 D38 D39
    have h4 : col 4 = col 5 :=
      forced (col 5) (col 2) (col 0) (col 4) D25.symm D05.symm D02.symm D24.symm D34.symm
    rw [h4] at D14
    have h9 : col 9 = col 5 :=
      forced (col 5) (col 2) (col 0) (col 9) D25.symm D05.symm D02.symm D29.symm D39.symm
    rw [h9] at D69 D79 D89
    have h7 : col 7 = col 2 :=
      forced (col 2) (col 0) (col 5) (col 7) D02.symm D25 D05 D07.symm D79
    rw [h7] at D67
    have h6 : col 6 = col 0 :=
      forced (col 0) (col 2) (col 5) (col 6) D02 D05 D25 D67 D69
    rw [h6] at D16
    have h1 : col 1 = col 2 :=
      forced (col 2) (col 0) (col 5) (col 1) D02.symm D25 D05 D16 D14
    rw [h1] at D18
    rcases tri (col 0) (col 2) (col 5) (col 8) D02 D05 D25 with h | h | h
    · exact (D38 h.symm).elim
    · exact (D18 h.symm).elim
    · exact (D89 h).elim
  · exact (D23 h3.symm).elim
  · rw [h3] at D34 D38 D39
    have h4 : col 4 = col 0 :=
      forced (col 0) (col 2) (col 5) (col 4) D02 D05 D25 D24.symm D34.symm
    rw [h4] at D14
    have h1 : col 1 = col 2 :=
      forced (col 2) (col 0) (col 5) (col 1) D02.symm D25 D05 D14 D15
    rw [h1] at D18
    have h9 : col 9 = col 0 :=
      forced (col 0) (col 2) (col 5) (col 9) D02 D05 D25 D29.symm D39.symm
    rw [h9] at D89
    have h8 : col 8 = col 2 :=
      forced (col 2) (col 0) (col 5) (col 8) D02.symm D25 D05 D89 D38.symm
    exact (D18 h8.symm).elim
