import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24985_aux
open PEqualNP.UniformTemplate

theorem wfAux_append (r d : ℕ) (o : Bool) :
    ∀ (A B : List Rule) (j : ℕ),
      wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B) := by
  intro A B
  induction A with
  | nil => intro j; simp [wfAux]
  | cons rl rest ih =>
    intro j
    simp only [List.cons_append, wfAux, ih, List.length_cons, Bool.and_assoc]
    congr 3
    omega

theorem wfAux_mono (r d d' : ℕ) (o : Bool) (h : d ≤ d') :
    ∀ (A : List Rule) (j : ℕ), wfAux r d o j A = true → wfAux r d' o j A = true := by
  intro A
  induction A with
  | nil => intro j _; simp [wfAux]
  | cons rl rest ih =>
    intro j hw
    simp only [wfAux, Bool.and_eq_true] at hw ⊢
    refine ⟨?_, ih _ hw.2⟩
    have h1 := hw.1
    cases rl <;> simp_all <;> omega

end PEqualNP.Outside.L_lib_24985_aux

theorem PEqualNP.Outside.L_lib_24985 : ∀ (r i : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o A = true →
  (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.prev i]) = true ↔ 1 ≤ i ∧ i ≤ A.length + 1) := by
  intro r i o A hA
  unfold PEqualNP.UniformTemplate.WellFormed at hA ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hA
  have hA' := PEqualNP.Outside.L_lib_24985_aux.wfAux_mono r A.length (A.length + 1) o
    (Nat.le_succ _) A 0 hA.2
  rw [PEqualNP.Outside.L_lib_24985_aux.wfAux_append]
  simp [PEqualNP.UniformTemplate.wfAux, hA']
