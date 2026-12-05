import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24987_aux

open PEqualNP.UniformTemplate

theorem wf_app (r d j : ℕ) (o : Bool) (A B : List Rule) :
    wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B) := by
  induction A generalizing j with
  | nil => simp [wfAux]
  | cons rl A ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons]
    rw [show j + 1 + A.length = j + (A.length + 1) by omega, Bool.and_assoc]

theorem main :
  ∀ (r a b : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.E a b :: B)) = true → 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r) ∧
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.eq a b :: B)) = true → 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r) ∧
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.lt a b :: B)) = true → o = true ∧ 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r) := by
  intro r a b o A B
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · simp only [WellFormed, Bool.and_eq_true, wf_app] at h
    obtain ⟨-, -, h⟩ := h
    simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at h
    tauto

end PEqualNP.Outside.L_lib_24987_aux

theorem PEqualNP.Outside.L_lib_24987 :
  ∀ (r a b : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.E a b :: B)) = true → 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r) ∧
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.eq a b :: B)) = true → 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r) ∧
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ (PEqualNP.UniformTemplate.Rule.lt a b :: B)) = true → o = true ∧ 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r) := by
  exact PEqualNP.Outside.L_lib_24987_aux.main
