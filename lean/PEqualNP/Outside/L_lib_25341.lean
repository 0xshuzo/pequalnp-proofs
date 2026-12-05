import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_25341 :
  ∀ (m : ℕ) (c s : ℕ → Fin 3) (w : Fin 3),
    c 0 ≠ w →
    c m ≠ c (m + 1) → c m ≠ s (m + 1) → (1 ≤ m → s m ≠ c (m + 1)) →
    c (m + 1) ≠ c (m + 2) → c (m + 1) ≠ s (m + 2) → s (m + 1) ≠ c (m + 2) →
    s (m + 1) ≠ w → s (m + 2) ≠ w →
    ((c 0 = c m ∨ c 0 = s m) ∧ (c m = w ∨ c 0 = c m)) →
    ((c 0 = c (m + 2) ∨ c 0 = s (m + 2)) ∧ (c (m + 2) = w ∨ c 0 = c (m + 2))) := by
  intro m c s w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have b1 := (c 0).isLt
    have b2 := (c (0 + 1)).isLt
    have b3 := (c (0 + 2)).isLt
    have b4 := (s 0).isLt
    have b5 := (s (0 + 1)).isLt
    have b6 := (s (0 + 2)).isLt
    have b7 := w.isLt
    clear h3
    simp only [ne_eq, Fin.ext_iff] at *
    omega
  · have h3' := h3 hm
    have b1 := (c 0).isLt
    have b2 := (c m).isLt
    have b3 := (c (m + 1)).isLt
    have b4 := (c (m + 2)).isLt
    have b5 := (s m).isLt
    have b6 := (s (m + 1)).isLt
    have b7 := (s (m + 2)).isLt
    have b8 := w.isLt
    clear h3
    simp only [ne_eq, Fin.ext_iff] at *
    omega
