import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26458_aux

def NN : List (List ℕ) := [[2, 5, 6], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [1, 6], [1, 7], [0, 1]]
def P : List ℕ := [0, 6, 7]
def nP : List ℕ := [1, 2, 0]
def Q : List ℕ := [1, 2, 5]
def nQ : List ℕ := [1, 2, 0]

def ip : ℕ → ℕ
  | 0 => 0
  | i + 1 => nP.getD (ip i) 0

def iq : ℕ → ℕ
  | 0 => 0
  | i + 1 => nQ.getD (iq i) 0

theorem stepP : ∀ r, r < P.length → nP.getD r 0 < P.length := by decide
theorem stepQ : ∀ r, r < Q.length → nQ.getD r 0 < Q.length := by decide

theorem ip_lt : ∀ i, ip i < P.length
  | 0 => by decide
  | i + 1 => stepP _ (ip_lt i)

theorem iq_lt : ∀ i, iq i < Q.length
  | 0 => by decide
  | i + 1 => stepQ _ (iq_lt i)

theorem arcP : ∀ r, r < P.length → P.getD (nP.getD r 0) 0 ∈ NN.getD (P.getD r 0) [] := by decide
theorem arcQ : ∀ r, r < Q.length → Q.getD (nQ.getD r 0) 0 ∈ NN.getD (Q.getD r 0) [] := by decide
theorem disj : ∀ r, r < P.length → ∀ s, s < Q.length → P.getD r 0 ≠ Q.getD s 0 := by decide

end PEqualNP.Outside.L_lib_26458_aux

theorem PEqualNP.Outside.L_lib_26458 : (let N : List (List ℕ) := [[2, 5, 6], [2, 3, 4], [3, 5, 6], [4, 6, 7], [0, 7], [1, 6], [1, 7], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  intro N
  refine ⟨fun i => PEqualNP.Outside.L_lib_26458_aux.P.getD (PEqualNP.Outside.L_lib_26458_aux.ip i) 0, fun i => PEqualNP.Outside.L_lib_26458_aux.Q.getD (PEqualNP.Outside.L_lib_26458_aux.iq i) 0, rfl, rfl, ?_, ?_⟩
  · intro i
    exact ⟨PEqualNP.Outside.L_lib_26458_aux.arcP _ (PEqualNP.Outside.L_lib_26458_aux.ip_lt i), PEqualNP.Outside.L_lib_26458_aux.arcQ _ (PEqualNP.Outside.L_lib_26458_aux.iq_lt i)⟩
  · intro i j
    exact PEqualNP.Outside.L_lib_26458_aux.disj _ (PEqualNP.Outside.L_lib_26458_aux.ip_lt i) _ (PEqualNP.Outside.L_lib_26458_aux.iq_lt j)
