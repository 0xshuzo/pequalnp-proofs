import PEqualNP.Defs

open PEqualNP.UniformTemplate

namespace PEqualNP.Outside.L_lib_24982

private theorem tailCheck (r d : Nat) (o : Bool) (A B : List Rule) (j : Nat)
    (h : wfAux r d o j A = true) :
    wfAux r (d + 1) o j (A ++ B) = wfAux r (d + 1) o (j + A.length) B := by
  induction A generalizing j with
  | nil => simp
  | cons x xs ih =>
    simp only [wfAux, Bool.and_eq_true] at h
    simp only [List.cons_append, wfAux, List.length_cons]
    rw [ih (j + 1) h.2, show j + 1 + xs.length = j + (xs.length + 1) by omega]
    have hx := h.1
    cases x <;> simp_all
    omega

end PEqualNP.Outside.L_lib_24982

theorem PEqualNP.Outside.L_lib_24982 : (∀ (r a b : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o A = true →
  (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.E a b]) = true ↔ 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r) ∧
  (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.eq a b]) = true ↔ 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r) ∧
  (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.lt a b]) = true ↔ o = true ∧ 1 ≤ a ∧ a ≤ r ∧ 1 ≤ b ∧ b ≤ r)) := by
  intro r a b o A h
  have hp := (Bool.and_eq_true_iff.mp h).2
  have tail (x : Rule) : WellFormed r o (A ++ [x]) =
      wfAux r (A.length + 1) o A.length [x] := by
    simpa [WellFormed] using
      PEqualNP.Outside.L_lib_24982.tailCheck r A.length o A [x] 0 hp
  simp [tail, wfAux, and_assoc]
