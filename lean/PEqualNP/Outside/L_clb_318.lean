import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_clb_318

lemma sum_ind_eq (left width t : ℕ) :
    (Finset.univ.sum (fun j : Fin width => if t ≤ left + j.val then (1 : ℚ) else 0)) =
      (width : ℚ) - ((min width (t - left) : ℕ) : ℚ) := by
  induction width with
  | zero =>
    simp
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases h : t ≤ left + w
    · have h1 : min (w + 1) (t - left) = min w (t - left) := by omega
      rw [if_pos h, h1]
      push_cast
      ring
    · have h1 : min (w + 1) (t - left) = w + 1 := by omega
      have h2 : min w (t - left) = w := by omega
      rw [if_neg h, h1, h2]
      push_cast
      ring

end PEqualNP.Outside.L_clb_318

theorem PEqualNP.Outside.L_clb_318 : (∀ (n left width : Nat) (weight : Fin n → ℚ) (yes no : Fin n → Nat),
  0 < width →
  let clip := fun (t : Nat) => min width (t - left)
  let accept := fun (t : Fin n → Nat) =>
    (Finset.univ.sum (fun i => weight i * (Finset.univ.sum (fun j : Fin width =>
      if t i ≤ left + j.val then (1 : ℚ) else 0)))) / (width : ℚ)
  accept yes - accept no =
    (Finset.univ.sum (fun i => weight i * ((clip (no i) : ℚ) - (clip (yes i) : ℚ)))) /
      (width : ℚ)) := by
  intro n left width weight yes no _
  dsimp only
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [PEqualNP.Outside.L_clb_318.sum_ind_eq, PEqualNP.Outside.L_clb_318.sum_ind_eq]
  ring
