import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26409_aux

def N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [1, 4, 5], [3, 5], [0, 1]]

def p : ℕ → ℕ := fun i => match i % 4 with | 0 => 0 | 1 => 2 | 2 => 4 | _ => 5
def q : ℕ → ℕ := fun j => match j % 2 with | 0 => 1 | _ => 3

lemma p_zero : p 0 = 0 := by decide
lemma q_zero : q 0 = 1 := by decide

lemma p_step : ∀ i : ℕ, p (i + 1) ∈ N.getD (p i) [] := by
  intro i
  have h : i % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h4 : i % 4
  · have hn : (i + 1) % 4 = 1 := by simp [Nat.add_mod, h4]
    simp [p, N, h4, hn]
  · have hn : (i + 1) % 4 = 2 := by simp [Nat.add_mod, h4]
    simp [p, N, h4, hn]
  · have hn : (i + 1) % 4 = 3 := by simp [Nat.add_mod, h4]
    simp [p, N, h4, hn]
  · have hn : (i + 1) % 4 = 0 := by simp [Nat.add_mod, h4]
    simp [p, N, h4, hn]

lemma q_step : ∀ j : ℕ, q (j + 1) ∈ N.getD (q j) [] := by
  intro j
  have h : j % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h2 : j % 2
  · have hn : (j + 1) % 2 = 1 := by simp [Nat.add_mod, h2]
    simp [q, N, h2, hn]
  · have hn : (j + 1) % 2 = 0 := by simp [Nat.add_mod, h2]
    simp [q, N, h2, hn]

lemma disjoint : ∀ i j : ℕ, p i ≠ q j := by
  intro i j
  have h : i % 4 < 4 := Nat.mod_lt _ (by decide)
  have h2 : j % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h4 : i % 4 <;> interval_cases hq : j % 2 <;> simp [p, q, h4, hq]

end PEqualNP.Outside.L_lib_26409_aux

theorem PEqualNP.Outside.L_lib_26409 : (let N : List (List ℕ) := [[2, 3], [3, 4], [3, 4], [1, 4, 5], [3, 5], [0, 1]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j)) := by
  refine ⟨PEqualNP.Outside.L_lib_26409_aux.p, PEqualNP.Outside.L_lib_26409_aux.q,
    PEqualNP.Outside.L_lib_26409_aux.p_zero,
    PEqualNP.Outside.L_lib_26409_aux.q_zero, ?_, ?_⟩
  · intro i
    exact ⟨PEqualNP.Outside.L_lib_26409_aux.p_step i,
      PEqualNP.Outside.L_lib_26409_aux.q_step i⟩
  · exact PEqualNP.Outside.L_lib_26409_aux.disjoint
