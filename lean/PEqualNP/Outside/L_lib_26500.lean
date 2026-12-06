import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26500_aux

def N0 : List (List ℕ) := [[1, 4], [3, 4, 6], [1, 3, 6], [0, 5], [2, 5], [0, 2], [0, 5]]

def sP : List ℕ := [1, 3, 0, 0, 0, 0, 0]

def sQ : List ℕ := [0, 0, 6, 0, 2, 2, 5]

def PS : List ℕ := [0, 1, 3]

def QS : List ℕ := [2, 4, 5, 6]

theorem cP : ∀ v ∈ PS, sP.getD v 0 ∈ PS ∧ sP.getD v 0 ∈ N0.getD v [] := by decide +kernel

theorem cQ : ∀ v ∈ QS, sQ.getD v 0 ∈ QS ∧ sQ.getD v 0 ∈ N0.getD v [] := by decide +kernel

theorem dj : ∀ v ∈ PS, v ∉ QS := by decide +kernel

theorem inv (s S : List ℕ) (x : ℕ) (hx : x ∈ S) (hc : ∀ v ∈ S, s.getD v 0 ∈ S) :
    ∀ i, (fun v => s.getD v 0)^[i] x ∈ S := by
  intro i
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact hc _ ih

end PEqualNP.Outside.L_lib_26500_aux

theorem PEqualNP.Outside.L_lib_26500 :
    let N : List (List ℕ) := [[1, 4], [3, 4, 6], [1, 3, 6], [0, 5], [2, 5], [0, 2], [0, 5]]
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
          (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
          (∀ i j : ℕ, p i ≠ q j) := by
  intro N
  have iP := PEqualNP.Outside.L_lib_26500_aux.inv _ _ 0 (by decide) (fun v hv => (PEqualNP.Outside.L_lib_26500_aux.cP v hv).1)
  have iQ := PEqualNP.Outside.L_lib_26500_aux.inv _ _ 2 (by decide) (fun v hv => (PEqualNP.Outside.L_lib_26500_aux.cQ v hv).1)
  refine ⟨fun i => (fun v => PEqualNP.Outside.L_lib_26500_aux.sP.getD v 0)^[i] 0,
    fun i => (fun v => PEqualNP.Outside.L_lib_26500_aux.sQ.getD v 0)^[i] 2, rfl, rfl, fun i => ?_, fun i j h => ?_⟩
  · simp only [Function.iterate_succ_apply']
    exact ⟨(PEqualNP.Outside.L_lib_26500_aux.cP _ (iP i)).2, (PEqualNP.Outside.L_lib_26500_aux.cQ _ (iQ i)).2⟩
  · beta_reduce at h
    have hi := iP i
    rw [h] at hi
    exact PEqualNP.Outside.L_lib_26500_aux.dj _ hi (iQ j)
