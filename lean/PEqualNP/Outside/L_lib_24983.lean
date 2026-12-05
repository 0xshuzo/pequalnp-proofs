import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24983_aux

open PEqualNP.UniformTemplate

theorem wf_app (r d : ℕ) (o : Bool) : ∀ (A rest : List Rule) (j : ℕ),
    wfAux r d o j (A ++ rest) = (wfAux r d o j A && wfAux r d o (j + A.length) rest)
  | [], rest, j => by simp [wfAux]
  | a :: A, rest, j => by
    rw [List.cons_append]
    simp only [wfAux]
    rw [wf_app r d o A rest (j + 1), Bool.and_assoc, List.length_cons,
      show j + 1 + A.length = j + (A.length + 1) by omega]

theorem wf_mono (r d d' : ℕ) (o : Bool) (hd : d ≤ d') : ∀ (A : List Rule) (j : ℕ),
    wfAux r d o j A = true → wfAux r d' o j A = true
  | [], _, _ => rfl
  | rl :: A, j, h => by
    cases rl <;> simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;>
      first
      | exact ⟨h.1, wf_mono r d d' o hd A (j + 1) h.2⟩
      | exact ⟨⟨h.1.1, by omega⟩, wf_mono r d d' o hd A (j + 1) h.2⟩

theorem main :
  ∀ (r i k : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r o A = true →
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.and i k]) = true ↔ 1 ≤ i ∧ i ≤ A.length ∧ 1 ≤ k ∧ k ≤ A.length) ∧
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.or i k]) = true ↔ 1 ≤ i ∧ i ≤ A.length ∧ 1 ≤ k ∧ k ≤ A.length) := by
  intro r i k o A hA
  unfold WellFormed at hA
  rw [Bool.and_eq_true] at hA
  have key : ∀ rl : Rule, WellFormed r o (A ++ [rl]) = true ↔
      wfAux r (A.length + 1) o A.length [rl] = true := by
    intro rl
    unfold WellFormed
    rw [wf_app, List.length_append, List.length_singleton, zero_add, Bool.and_eq_true, Bool.and_eq_true]
    constructor
    · exact fun h => h.2.2
    · exact fun h => ⟨by simp, wf_mono r A.length (A.length + 1) o (by omega) A 0 hA.2, h⟩
  refine ⟨(key _).trans ?_, (key _).trans ?_⟩ <;> simp [wfAux, and_assoc]

end PEqualNP.Outside.L_lib_24983_aux

theorem PEqualNP.Outside.L_lib_24983 :
  ∀ (r i k : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.WellFormed r o A = true →
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.and i k]) = true ↔ 1 ≤ i ∧ i ≤ A.length ∧ 1 ≤ k ∧ k ≤ A.length) ∧
    (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.or i k]) = true ↔ 1 ≤ i ∧ i ≤ A.length ∧ 1 ≤ k ∧ k ≤ A.length) := by
  exact PEqualNP.Outside.L_lib_24983_aux.main
