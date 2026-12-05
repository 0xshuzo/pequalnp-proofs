import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25330 :
  ∀ (i : ℕ) (c s : ℕ → Fin 3) (w : Fin 3),
    (c i = w → s i ≠ w ∧ s i ≠ c (i + 1)) →
    s (i + 1) ≠ w → s (i + 2) ≠ w →
    c i ≠ c (i + 1) → c i ≠ s (i + 1) →
    c (i + 1) ≠ c (i + 2) → c (i + 1) ≠ s (i + 2) → s (i + 1) ≠ c (i + 2) →
    (if c (i + 2) = w then s (i + 2) else c (i + 2)) = (if c i = w then s i else c i) := by
  intro i c s w h0 h1 h2 h3 h4 h5 h6 h7
  have a0 := (c i).isLt
  have a1 := (c (i + 1)).isLt
  have a2 := (c (i + 2)).isLt
  have b0 := (s i).isLt
  have b1 := (s (i + 1)).isLt
  have b2 := (s (i + 2)).isLt
  have aw := w.isLt
  simp only [ne_eq, Fin.ext_iff] at *
  split_ifs <;> omega
