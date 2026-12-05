import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24979_aux
open PEqualNP.UniformTemplate

theorem wf_prefix (r d d' : Nat) (o : Bool) (B : List Rule) :
    ∀ (A : List Rule) (j : Nat), (∀ i : Nat, Rule.prev i ∈ A → i ≤ d') →
      wfAux r d o j (A ++ B) = true → wfAux r d' o j A = true := by
  intro A
  induction A with
  | nil => intro j _ _; simp [wfAux]
  | cons rl rest ih =>
    intro j hp h
    simp only [List.cons_append, wfAux, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ih (j + 1) (fun i hi => hp i (List.mem_cons_of_mem _ hi)) h2⟩
    cases rl with
    | prev i =>
      have := hp i (List.mem_cons_self ..)
      simp only [decide_eq_true_eq] at h1 ⊢
      exact ⟨h1.1, this⟩
    | _ => exact h1

end PEqualNP.Outside.L_lib_24979_aux

theorem PEqualNP.Outside.L_lib_24979 : (
  ∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
    A ≠ [] → (∀ i : ℕ, PEqualNP.UniformTemplate.Rule.prev i ∈ A → i ≤ A.length) →
    PEqualNP.UniformTemplate.WellFormed r o (A ++ B) = true → PEqualNP.UniformTemplate.WellFormed r o A = true
  ) := by
  intro r o A B hA hp h
  unfold PEqualNP.UniformTemplate.WellFormed at h ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h ⊢
  exact ⟨hA, PEqualNP.Outside.L_lib_24979_aux.wf_prefix r _ _ o B A 0 hp h.2⟩
