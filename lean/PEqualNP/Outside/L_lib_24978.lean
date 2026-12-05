import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24978_aux

open PEqualNP.UniformTemplate

theorem wf_app (r d j : ℕ) (o : Bool) (A B : List Rule) :
    wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B) := by
  induction A generalizing j with
  | nil => simp [wfAux]
  | cons rl A ih =>
    simp only [List.cons_append, wfAux, ih, List.length_cons]
    rw [show j + 1 + A.length = j + (A.length + 1) by omega, Bool.and_assoc]

theorem main :
  ∀ (r d j : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.wfAux r d o j (A ++ B) = (PEqualNP.UniformTemplate.wfAux r d o j A && PEqualNP.UniformTemplate.wfAux r d o (j + A.length) B) := by
  intro r d j o A B
  exact wf_app r d j o A B

end PEqualNP.Outside.L_lib_24978_aux

theorem PEqualNP.Outside.L_lib_24978 :
  ∀ (r d j : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
    PEqualNP.UniformTemplate.wfAux r d o j (A ++ B) = (PEqualNP.UniformTemplate.wfAux r d o j A && PEqualNP.UniformTemplate.wfAux r d o (j + A.length) B) := by
  exact PEqualNP.Outside.L_lib_24978_aux.main
