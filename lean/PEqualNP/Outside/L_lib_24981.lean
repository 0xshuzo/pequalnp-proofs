import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24981_aux

open PEqualNP.UniformTemplate

theorem wfAux_append (r d : ℕ) (o : Bool) (B : List Rule) :
    ∀ (A : List Rule) (j : ℕ), wfAux r d o j (A ++ B) = (wfAux r d o j A && wfAux r d o (j + A.length) B)
  | [], j => by simp [wfAux]
  | rl :: A, j => by
    rw [List.cons_append]
    simp only [wfAux]
    rw [wfAux_append r d o B A (j + 1), List.length_cons,
      show j + 1 + A.length = j + (A.length + 1) by omega, Bool.and_assoc]

theorem wfAux_mono (r d d' : ℕ) (o : Bool) (hd : d ≤ d') :
    ∀ (A : List Rule) (j : ℕ), wfAux r d o j A = true → wfAux r d' o j A = true
  | [], j, _ => by simp [wfAux]
  | rl :: A, j, h => by
    simp only [wfAux, Bool.and_eq_true] at h ⊢
    refine ⟨?_, wfAux_mono r d d' o hd A (j + 1) h.2⟩
    have h1 := h.1
    cases rl <;> simp only [decide_eq_true_eq] at h1 ⊢ <;> first | exact h1 | omega

end PEqualNP.Outside.L_lib_24981_aux

open PEqualNP.Outside.L_lib_24981_aux in
theorem PEqualNP.Outside.L_lib_24981 :
    (∀ (r : ℕ) (o : Bool) (A B : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o A = true →
  (PEqualNP.UniformTemplate.WellFormed r o (A ++ B) = true ↔ PEqualNP.UniformTemplate.wfAux r (A.length + B.length) o A.length B = true)) := by
  intro r o A B hA
  unfold PEqualNP.UniformTemplate.WellFormed at hA ⊢
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hA
  obtain ⟨hne, hw⟩ := hA
  have hw' := wfAux_mono r A.length (A.length + B.length) o (Nat.le_add_right _ _) A 0 hw
  have hne' : (A ++ B).isEmpty = false := by
    simp [List.isEmpty_eq_false_iff, hne]
  rw [hne', List.length_append, wfAux_append, hw', Nat.zero_add]
  simp
