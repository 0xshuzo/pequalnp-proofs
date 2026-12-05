import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_24984_aux

open PEqualNP.UniformTemplate

theorem wfAux_cons1 (r d : ℕ) (o : Bool) (j : ℕ) (rl : Rule) (rest : List Rule) :
    wfAux r d o j (rl :: rest) = (wfAux r d o j [rl] && wfAux r d o (j + 1) rest) := by
  simp only [wfAux, Bool.and_true]

theorem wfAux_append (r d : ℕ) (o : Bool) (x : Rule) :
    ∀ (L : List Rule) (j : ℕ),
      wfAux r d o j (L ++ [x]) = (wfAux r d o j L && wfAux r d o (j + L.length) [x])
  | [], j => by simp [wfAux]
  | rl :: rest, j => by
    have ih := wfAux_append r d o x rest (j + 1)
    have hj : j + 1 + rest.length = j + (rl :: rest).length := by
      simp only [List.length_cons]; omega
    rw [List.cons_append, wfAux_cons1 r d o j rl (rest ++ [x]), ih,
      wfAux_cons1 r d o j rl rest, hj, Bool.and_assoc]

theorem wfAux_mono (r d d' : ℕ) (o : Bool) (h : d ≤ d') :
    ∀ (L : List Rule) (j : ℕ), wfAux r d o j L = true → wfAux r d' o j L = true
  | [], j => fun _ => rfl
  | rl :: rest, j => by
    intro hw
    rw [wfAux_cons1, Bool.and_eq_true] at hw
    rw [wfAux_cons1, Bool.and_eq_true]
    refine ⟨?_, wfAux_mono r d d' o h rest (j + 1) hw.2⟩
    have h1 := hw.1
    cases rl with
    | prev i =>
      simp [wfAux] at h1 ⊢
      omega
    | _ => exact h1

theorem wf_snoc (r : ℕ) (o : Bool) (A : List Rule) (x : Rule)
    (hA : WellFormed r o A = true) :
    WellFormed r o (A ++ [x]) = wfAux r (A.length + 1) o A.length [x] := by
  unfold WellFormed at hA ⊢
  rw [Bool.and_eq_true] at hA
  have hm : wfAux r (A.length + 1) o 0 A = true :=
    wfAux_mono r A.length (A.length + 1) o (Nat.le_succ _) A 0 hA.2
  rw [List.length_append, List.length_singleton, wfAux_append, hm, Nat.zero_add]
  simp

end PEqualNP.Outside.L_lib_24984_aux

theorem PEqualNP.Outside.L_lib_24984 : ∀ (r a i : ℕ) (o : Bool) (A : List PEqualNP.UniformTemplate.Rule),
  PEqualNP.UniformTemplate.WellFormed r o A = true →
  (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.not i]) = true ↔ 1 ≤ i ∧ i ≤ A.length) ∧
  (PEqualNP.UniformTemplate.WellFormed r o (A ++ [PEqualNP.UniformTemplate.Rule.ex a i]) = true ↔ 1 ≤ a ∧ a ≤ r ∧ 1 ≤ i ∧ i ≤ A.length) := by
  intro r a i o A hA
  rw [PEqualNP.Outside.L_lib_24984_aux.wf_snoc r o A _ hA,
    PEqualNP.Outside.L_lib_24984_aux.wf_snoc r o A _ hA]
  simp [PEqualNP.UniformTemplate.wfAux, and_assoc]
