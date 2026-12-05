import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24980_aux
open PEqualNP.UniformTemplate

private lemma wfAux_mono (r r' d d' : ℕ) (o o' : Bool) (A : List Rule)
    (hr : r ≤ r') (hd : d ≤ d') (ho : o = true → o' = true) :
    ∀ j j', j ≤ j' → wfAux r d o j A = true → wfAux r' d' o' j' A = true := by
  induction A with
  | nil => intro _ _ _ _; rfl
  | cons rl rest ih =>
    intro j j' hj h
    simp only [wfAux, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with ⟨h1, h2⟩
    refine ⟨?_, ih (j + 1) (j' + 1) (by omega) h2⟩
    cases rl with
    | E a b | eq a b => simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢; omega
    | lt a b =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
      exact ⟨⟨ho h1.1.1, by omega⟩, by omega⟩
    | and i k | or i k => simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢; omega
    | not i => simp only [decide_eq_true_eq] at h1 ⊢; omega
    | ex a i => simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢; omega
    | prev i => simp only [decide_eq_true_eq] at h1 ⊢; omega

end PEqualNP.Outside.L_lib_24980_aux

theorem PEqualNP.Outside.L_lib_24980 : ∀ (r r' d d' j j' : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule),
  r ≤ r' → d ≤ d' → j ≤ j' → PEqualNP.UniformTemplate.wfAux r d o j A = true →
  PEqualNP.UniformTemplate.wfAux r' d' o j' A = true ∧ PEqualNP.UniformTemplate.wfAux r' d' true j' A = true := by
  intro r r' d d' j j' o A hr hd hj h
  exact ⟨PEqualNP.Outside.L_lib_24980_aux.wfAux_mono r r' d d' o o A hr hd id j j' hj h,
         PEqualNP.Outside.L_lib_24980_aux.wfAux_mono r r' d d' o true A hr hd (fun _ => rfl) j j' hj h⟩
