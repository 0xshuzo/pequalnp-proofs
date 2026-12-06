import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_lib_25394

namespace PEqualNP.Outside.L_lib_25457_aux

def inc (v i : ℕ) : ℕ :=
  ([[0, 1, 2, 3], [0, 4, 5, 6], [1, 4, 7, 8], [2, 5, 7, 9], [3, 6, 8, 9]].getD v []).getD i 0

theorem inc_lt : ∀ v i : ℕ, v < 5 → i < 4 → inc v i < 10 := by
  intro v i hv hi
  interval_cases v <;> interval_cases i <;> decide

theorem inc_two : ∀ j : ℕ, j < 10 →
    ((Finset.range 5 ×ˢ Finset.range 4).filter (fun p => inc p.1 p.2 = j)).card = 2 := by
  intro j hj
  interval_cases j <;> decide

theorem inc_deg : ∀ v : ℕ, v < 5 → 4 ≤ ((Finset.range 5).filter (fun u => u ≠ v ∧ ∃ i : ℕ, i < 4 ∧
    ∃ i' : ℕ, i' < 4 ∧ inc v i = inc u i')).card := by
  intro v hv
  interval_cases v <;> decide

end PEqualNP.Outside.L_lib_25457_aux

open PEqualNP.Outside.L_lib_25457_aux in
theorem PEqualNP.Outside.L_lib_25457 : (∀ N : ℕ, 60 ≤ N → ¬ ∃ rules : List PEqualNP.UniformTemplate.Rule, PEqualNP.UniformTemplate.WellFormed 4 false rules = true ∧ PEqualNP.UniformTemplate.rightTo N 4 rules = true) := by
  intro N hN
  exact PEqualNP.Outside.L_lib_25394 4 5 10 N inc (by norm_num) (by norm_num) inc_lt inc_two inc_deg
    (by omega)
