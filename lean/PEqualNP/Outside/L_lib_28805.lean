import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

namespace PEqualNP.Outside.L_lib_28805

def base (vertex : Fin 11) : List (Fin 11) :=
  ![[1, 2], [3, 7], [1, 6], [4, 8], [0, 5], [0, 9], [1, 3], [3, 4], [4, 10], [0, 1], [4, 5]] vertex

def Good (extra : Fin 11 → Fin 11) (vertices : Finset (Fin 11)) : Prop :=
  ∀ vertex, (∃ target ∈ base vertex, (target ∈ vertices ↔ vertex ∈ vertices)) ∨
    (extra vertex ∈ vertices ↔ vertex ∈ vertices)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cover (extra : Fin 11 → Fin 11)
    (avoid : ∀ vertex, extra vertex ≠ vertex ∧ extra vertex ∉ base vertex) :
    ∃ vertices : Finset (Fin 11), 2 ∈ vertices ∧ 9 ∉ vertices ∧ Good extra vertices := by
  classical
  by_contra noGood
  have limits0 : extra 0 ≠ 0 ∧ extra 0 ≠ 1 ∧ extra 0 ≠ 2 := by simpa [base] using avoid 0
  have limits1 : extra 1 ≠ 1 ∧ extra 1 ≠ 3 ∧ extra 1 ≠ 7 := by simpa [base] using avoid 1
  have limits2 : extra 2 ≠ 2 ∧ extra 2 ≠ 1 ∧ extra 2 ≠ 6 := by simpa [base] using avoid 2
  have limits3 : extra 3 ≠ 3 ∧ extra 3 ≠ 4 ∧ extra 3 ≠ 8 := by simpa [base] using avoid 3
  have limits4 : extra 4 ≠ 4 ∧ extra 4 ≠ 0 ∧ extra 4 ≠ 5 := by simpa [base] using avoid 4
  have limits5 : extra 5 ≠ 5 ∧ extra 5 ≠ 0 ∧ extra 5 ≠ 9 := by simpa [base] using avoid 5
  have limits6 : extra 6 ≠ 6 ∧ extra 6 ≠ 1 ∧ extra 6 ≠ 3 := by simpa [base] using avoid 6
  have limits7 : extra 7 ≠ 7 ∧ extra 7 ≠ 3 ∧ extra 7 ≠ 4 := by simpa [base] using avoid 7
  have limits8 : extra 8 ≠ 8 ∧ extra 8 ≠ 4 ∧ extra 8 ≠ 10 := by simpa [base] using avoid 8
  have limits9 : extra 9 ≠ 9 ∧ extra 9 ≠ 0 ∧ extra 9 ≠ 1 := by simpa [base] using avoid 9
  have limits10 : extra 10 ≠ 10 ∧ extra 10 ≠ 4 ∧ extra 10 ≠ 5 := by simpa [base] using avoid 10
  have excluded0 : ¬ (extra 5 = 2 ∨ extra 5 = 3 ∨ extra 5 = 6 ∨ extra 5 = 8 ∨ extra 5 = 10) := by
    intro hvalue
    apply noGood
    refine ⟨{2, 3, 5, 6, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 5 ∧ target ≠ 0 ∧ target ≠ 9) → (target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8 ∨ target = 10) → (target ∈ ({2, 3, 5, 6, 8, 10} : Finset (Fin 11)) ↔ (5 : Fin 11) ∈ ({2, 3, 5, 6, 8, 10} : Finset (Fin 11))))
        (extra 5) limits5 hvalue
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded1 : ¬ (extra 9 = 3 ∨ extra 9 = 5 ∨ extra 9 = 6 ∨ extra 9 = 8 ∨ extra 9 = 10) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 1, 2, 4, 7}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 9 ∧ target ≠ 0 ∧ target ≠ 1) → (target = 3 ∨ target = 5 ∨ target = 6 ∨ target = 8 ∨ target = 10) → (target ∈ ({0, 1, 2, 4, 7} : Finset (Fin 11)) ↔ (9 : Fin 11) ∈ ({0, 1, 2, 4, 7} : Finset (Fin 11))))
        (extra 9) limits9 hvalue
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded2 : ¬ (extra 7 = 1 ∨ extra 7 = 5 ∨ extra 7 = 8 ∨ extra 7 = 9 ∨ extra 7 = 10) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 3, 4, 6}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 7 ∧ target ≠ 3 ∧ target ≠ 4) → (target = 1 ∨ target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10) → (target ∈ ({0, 2, 3, 4, 6} : Finset (Fin 11)) ↔ (7 : Fin 11) ∈ ({0, 2, 3, 4, 6} : Finset (Fin 11))))
        (extra 7) limits7 hvalue
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded3 : ¬ (extra 10 = 0 ∨ extra 10 = 2 ∨ extra 10 = 3 ∨ extra 10 = 6 ∨ extra 10 = 8) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 3, 6, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 10 ∧ target ≠ 4 ∧ target ≠ 5) → (target = 0 ∨ target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8) → (target ∈ ({0, 2, 3, 6, 8, 10} : Finset (Fin 11)) ↔ (10 : Fin 11) ∈ ({0, 2, 3, 6, 8, 10} : Finset (Fin 11))))
        (extra 10) limits10 hvalue
  have excluded4 : ¬ (extra 6 = 0 ∨ extra 6 = 2 ∨ extra 6 = 4 ∨ extra 6 = 7) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 4, 6, 7}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 6 ∧ target ≠ 1 ∧ target ≠ 3) → (target = 0 ∨ target = 2 ∨ target = 4 ∨ target = 7) → (target ∈ ({0, 2, 4, 6, 7} : Finset (Fin 11)) ↔ (6 : Fin 11) ∈ ({0, 2, 4, 6, 7} : Finset (Fin 11))))
        (extra 6) limits6 hvalue
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded5 : ¬ (extra 1 = 5 ∨ extra 1 = 8 ∨ extra 1 = 9 ∨ extra 1 = 10) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 3, 4, 6, 7}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10) → (target ∈ ({0, 2, 3, 4, 6, 7} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({0, 2, 3, 4, 6, 7} : Finset (Fin 11))))
        (extra 1) limits1 hvalue
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded6 : ¬ (extra 8 = 0 ∨ extra 8 = 2 ∨ extra 8 = 3 ∨ extra 8 = 6) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 3, 6, 8}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 8 ∧ target ≠ 4 ∧ target ≠ 10) → (target = 0 ∨ target = 2 ∨ target = 3 ∨ target = 6) → (target ∈ ({0, 2, 3, 6, 8} : Finset (Fin 11)) ↔ (8 : Fin 11) ∈ ({0, 2, 3, 6, 8} : Finset (Fin 11))))
        (extra 8) limits8 hvalue
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded7 : ¬ (extra 4 = 1 ∨ extra 4 = 7 ∨ extra 4 = 9) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 3, 5, 6, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 4 ∧ target ≠ 0 ∧ target ≠ 5) → (target = 1 ∨ target = 7 ∨ target = 9) → (target ∈ ({0, 2, 3, 5, 6, 8, 10} : Finset (Fin 11)) ↔ (4 : Fin 11) ∈ ({0, 2, 3, 5, 6, 8, 10} : Finset (Fin 11))))
        (extra 4) limits4 hvalue
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded8 : ¬ (extra 2 = 0 ∨ extra 2 = 4 ∨ extra 2 = 5) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 4, 5}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 2 ∧ target ≠ 1 ∧ target ≠ 6) → (target = 0 ∨ target = 4 ∨ target = 5) → (target ∈ ({0, 2, 4, 5} : Finset (Fin 11)) ↔ (2 : Fin 11) ∈ ({0, 2, 4, 5} : Finset (Fin 11))))
        (extra 2) limits2 hvalue
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 10 ∧ target ≠ 4 ∧ target ≠ 5) → (¬ (target = 0 ∨ target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8)) → (target ∈ ({0, 2, 4, 5} : Finset (Fin 11)) ↔ (10 : Fin 11) ∈ ({0, 2, 4, 5} : Finset (Fin 11))))
        (extra 10) limits10 excluded3
  have excluded9 : ¬ (extra 3 = 0 ∨ extra 3 = 2 ∨ extra 3 = 6) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 3, 6}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 3 ∧ target ≠ 4 ∧ target ≠ 8) → (target = 0 ∨ target = 2 ∨ target = 6) → (target ∈ ({0, 2, 3, 6} : Finset (Fin 11)) ↔ (3 : Fin 11) ∈ ({0, 2, 3, 6} : Finset (Fin 11))))
        (extra 3) limits3 hvalue
    · exact Or.inl ⟨5, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded10 : ¬ (extra 0 = 5 ∨ extra 0 = 9) := by
    intro hvalue
    apply noGood
    refine ⟨{1, 2, 3, 4, 6, 7, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 0 ∧ target ≠ 1 ∧ target ≠ 2) → (target = 5 ∨ target = 9) → (target ∈ ({1, 2, 3, 4, 6, 7, 8, 10} : Finset (Fin 11)) ↔ (0 : Fin 11) ∈ ({1, 2, 3, 4, 6, 7, 8, 10} : Finset (Fin 11))))
        (extra 0) limits0 hvalue
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 4 ∧ target ≠ 0 ∧ target ≠ 5) → (¬ (target = 1 ∨ target = 7 ∨ target = 9)) → (target ∈ ({1, 2, 3, 4, 6, 7, 8, 10} : Finset (Fin 11)) ↔ (4 : Fin 11) ∈ ({1, 2, 3, 4, 6, 7, 8, 10} : Finset (Fin 11))))
        (extra 4) limits4 excluded7
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded11 : ¬ (extra 6 = 10) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 4, 6, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 6 ∧ target ≠ 1 ∧ target ≠ 3) → (¬ (target = 0 ∨ target = 2 ∨ target = 4 ∨ target = 7)) → (target = 10) → (target ∈ ({0, 2, 4, 6, 10} : Finset (Fin 11)) ↔ (6 : Fin 11) ∈ ({0, 2, 4, 6, 10} : Finset (Fin 11))))
        (extra 6) limits6 excluded4 hvalue
    · exact Or.inl ⟨3, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 8 ∧ target ≠ 4 ∧ target ≠ 10) → (¬ (target = 0 ∨ target = 2 ∨ target = 3 ∨ target = 6)) → (target ∈ ({0, 2, 4, 6, 10} : Finset (Fin 11)) ↔ (8 : Fin 11) ∈ ({0, 2, 4, 6, 10} : Finset (Fin 11))))
        (extra 8) limits8 excluded6
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded12 : ¬ (extra 2 = 7) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 4, 7}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 2 ∧ target ≠ 1 ∧ target ≠ 6) → (¬ (target = 0 ∨ target = 4 ∨ target = 5)) → (target = 7) → (target ∈ ({0, 2, 4, 7} : Finset (Fin 11)) ↔ (2 : Fin 11) ∈ ({0, 2, 4, 7} : Finset (Fin 11))))
        (extra 2) limits2 excluded8 hvalue
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded13 : ¬ (extra 1 = 0) := by
    intro hvalue
    apply noGood
    refine ⟨{2, 3, 4, 6, 7, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (¬ (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (target = 0) → (target ∈ ({2, 3, 4, 6, 7, 8, 10} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({2, 3, 4, 6, 7, 8, 10} : Finset (Fin 11))))
        (extra 1) limits1 excluded5 hvalue
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 4 ∧ target ≠ 0 ∧ target ≠ 5) → (¬ (target = 1 ∨ target = 7 ∨ target = 9)) → (target ∈ ({2, 3, 4, 6, 7, 8, 10} : Finset (Fin 11)) ↔ (4 : Fin 11) ∈ ({2, 3, 4, 6, 7, 8, 10} : Finset (Fin 11))))
        (extra 4) limits4 excluded7
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded14 : ¬ (extra 6 = 8) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 4, 6, 8}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 3 ∧ target ≠ 4 ∧ target ≠ 8) → (¬ (target = 0 ∨ target = 2 ∨ target = 6)) → (target ∈ ({0, 2, 4, 6, 8} : Finset (Fin 11)) ↔ (3 : Fin 11) ∈ ({0, 2, 4, 6, 8} : Finset (Fin 11))))
        (extra 3) limits3 excluded9
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 6 ∧ target ≠ 1 ∧ target ≠ 3) → (¬ (target = 0 ∨ target = 2 ∨ target = 4 ∨ target = 7)) → (¬ (target = 10)) → (target = 8) → (target ∈ ({0, 2, 4, 6, 8} : Finset (Fin 11)) ↔ (6 : Fin 11) ∈ ({0, 2, 4, 6, 8} : Finset (Fin 11))))
        (extra 6) limits6 excluded4 excluded11 hvalue
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded15 : ¬ (extra 2 = 10) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 4, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 2 ∧ target ≠ 1 ∧ target ≠ 6) → (¬ (target = 0 ∨ target = 4 ∨ target = 5)) → (¬ (target = 7)) → (target = 10) → (target ∈ ({0, 2, 4, 10} : Finset (Fin 11)) ↔ (2 : Fin 11) ∈ ({0, 2, 4, 10} : Finset (Fin 11))))
        (extra 2) limits2 excluded8 excluded12 hvalue
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 8 ∧ target ≠ 4 ∧ target ≠ 10) → (¬ (target = 0 ∨ target = 2 ∨ target = 3 ∨ target = 6)) → (target ∈ ({0, 2, 4, 10} : Finset (Fin 11)) ↔ (8 : Fin 11) ∈ ({0, 2, 4, 10} : Finset (Fin 11))))
        (extra 8) limits8 excluded6
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded16 : ¬ (extra 9 = 7) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 1, 2, 4, 6}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (¬ (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (¬ (target = 0)) → (target ∈ ({0, 1, 2, 4, 6} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({0, 1, 2, 4, 6} : Finset (Fin 11))))
        (extra 1) limits1 excluded5 excluded13
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 9 ∧ target ≠ 0 ∧ target ≠ 1) → (¬ (target = 3 ∨ target = 5 ∨ target = 6 ∨ target = 8 ∨ target = 10)) → (target = 7) → (target ∈ ({0, 1, 2, 4, 6} : Finset (Fin 11)) ↔ (9 : Fin 11) ∈ ({0, 1, 2, 4, 6} : Finset (Fin 11))))
        (extra 9) limits9 excluded1 hvalue
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded17 : ¬ (extra 1 = 2) := by
    intro hvalue
    apply noGood
    refine ⟨{1, 2}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 0 ∧ target ≠ 1 ∧ target ≠ 2) → (¬ (target = 5 ∨ target = 9)) → (target ∈ ({1, 2} : Finset (Fin 11)) ↔ (0 : Fin 11) ∈ ({1, 2} : Finset (Fin 11))))
        (extra 0) limits0 excluded10
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (¬ (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (¬ (target = 0)) → (target = 2) → (target ∈ ({1, 2} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({1, 2} : Finset (Fin 11))))
        (extra 1) limits1 excluded5 excluded13 hvalue
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded18 : ¬ (extra 6 = 5) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 2, 4, 5, 6}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨2, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 6 ∧ target ≠ 1 ∧ target ≠ 3) → (¬ (target = 0 ∨ target = 2 ∨ target = 4 ∨ target = 7)) → (¬ (target = 10)) → (¬ (target = 8)) → (target = 5) → (target ∈ ({0, 2, 4, 5, 6} : Finset (Fin 11)) ↔ (6 : Fin 11) ∈ ({0, 2, 4, 5, 6} : Finset (Fin 11))))
        (extra 6) limits6 excluded4 excluded11 excluded14 hvalue
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 10 ∧ target ≠ 4 ∧ target ≠ 5) → (¬ (target = 0 ∨ target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8)) → (target ∈ ({0, 2, 4, 5, 6} : Finset (Fin 11)) ↔ (10 : Fin 11) ∈ ({0, 2, 4, 5, 6} : Finset (Fin 11))))
        (extra 10) limits10 excluded3
  have excluded19 : ¬ (extra 9 = 4) := by
    intro hvalue
    apply noGood
    refine ⟨{0, 1, 2, 6, 7}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
    · exact Or.inl ⟨9, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 7 ∧ target ≠ 3 ∧ target ≠ 4) → (¬ (target = 1 ∨ target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (target ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) ↔ (7 : Fin 11) ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11))))
        (extra 7) limits7 excluded2
    · exact Or.inl ⟨4, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 9 ∧ target ≠ 0 ∧ target ≠ 1) → (¬ (target = 3 ∨ target = 5 ∨ target = 6 ∨ target = 8 ∨ target = 10)) → (¬ (target = 7)) → (target = 4) → (target ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11)) ↔ (9 : Fin 11) ∈ ({0, 1, 2, 6, 7} : Finset (Fin 11))))
        (extra 9) limits9 excluded1 excluded16 hvalue
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded20 : ¬ (extra 7 = 0) := by
    intro hvalue
    apply noGood
    refine ⟨{2, 3, 4, 6, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 4 ∧ target ≠ 0 ∧ target ≠ 5) → (¬ (target = 1 ∨ target = 7 ∨ target = 9)) → (target ∈ ({2, 3, 4, 6, 8, 10} : Finset (Fin 11)) ↔ (4 : Fin 11) ∈ ({2, 3, 4, 6, 8, 10} : Finset (Fin 11))))
        (extra 4) limits4 excluded7
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 7 ∧ target ≠ 3 ∧ target ≠ 4) → (¬ (target = 1 ∨ target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (target = 0) → (target ∈ ({2, 3, 4, 6, 8, 10} : Finset (Fin 11)) ↔ (7 : Fin 11) ∈ ({2, 3, 4, 6, 8, 10} : Finset (Fin 11))))
        (extra 7) limits7 excluded2 hvalue
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded21 : ¬ (extra 0 = 3 ∨ extra 0 = 4 ∨ extra 0 = 8 ∨ extra 0 = 10) := by
    intro hvalue
    apply noGood
    refine ⟨{1, 2, 6, 7}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 0 ∧ target ≠ 1 ∧ target ≠ 2) → (¬ (target = 5 ∨ target = 9)) → (target = 3 ∨ target = 4 ∨ target = 8 ∨ target = 10) → (target ∈ ({1, 2, 6, 7} : Finset (Fin 11)) ↔ (0 : Fin 11) ∈ ({1, 2, 6, 7} : Finset (Fin 11))))
        (extra 0) limits0 excluded10 hvalue
    · exact Or.inl ⟨7, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 7 ∧ target ≠ 3 ∧ target ≠ 4) → (¬ (target = 1 ∨ target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (¬ (target = 0)) → (target ∈ ({1, 2, 6, 7} : Finset (Fin 11)) ↔ (7 : Fin 11) ∈ ({1, 2, 6, 7} : Finset (Fin 11))))
        (extra 7) limits7 excluded2 excluded20
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded22 : ¬ (extra 0 = 6) := by
    intro hvalue
    apply noGood
    refine ⟨{1, 2, 3, 4, 5, 7, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 0 ∧ target ≠ 1 ∧ target ≠ 2) → (¬ (target = 5 ∨ target = 9)) → (¬ (target = 3 ∨ target = 4 ∨ target = 8 ∨ target = 10)) → (target = 6) → (target ∈ ({1, 2, 3, 4, 5, 7, 8, 10} : Finset (Fin 11)) ↔ (0 : Fin 11) ∈ ({1, 2, 3, 4, 5, 7, 8, 10} : Finset (Fin 11))))
        (extra 0) limits0 excluded10 excluded21 hvalue
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 5 ∧ target ≠ 0 ∧ target ≠ 9) → (¬ (target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8 ∨ target = 10)) → (target ∈ ({1, 2, 3, 4, 5, 7, 8, 10} : Finset (Fin 11)) ↔ (5 : Fin 11) ∈ ({1, 2, 3, 4, 5, 7, 8, 10} : Finset (Fin 11))))
        (extra 5) limits5 excluded0
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 6 ∧ target ≠ 1 ∧ target ≠ 3) → (¬ (target = 0 ∨ target = 2 ∨ target = 4 ∨ target = 7)) → (¬ (target = 10)) → (¬ (target = 8)) → (¬ (target = 5)) → (target ∈ ({1, 2, 3, 4, 5, 7, 8, 10} : Finset (Fin 11)) ↔ (6 : Fin 11) ∈ ({1, 2, 3, 4, 5, 7, 8, 10} : Finset (Fin 11))))
        (extra 6) limits6 excluded4 excluded11 excluded14 excluded18
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
  have excluded23 : ¬ (extra 4 = 2 ∨ extra 4 = 6) := by
    intro hvalue
    apply noGood
    refine ⟨{1, 2, 4, 6}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 0 ∧ target ≠ 1 ∧ target ≠ 2) → (¬ (target = 5 ∨ target = 9)) → (¬ (target = 3 ∨ target = 4 ∨ target = 8 ∨ target = 10)) → (¬ (target = 6)) → (target ∈ ({1, 2, 4, 6} : Finset (Fin 11)) ↔ (0 : Fin 11) ∈ ({1, 2, 4, 6} : Finset (Fin 11))))
        (extra 0) limits0 excluded10 excluded21 excluded22
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (¬ (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (¬ (target = 0)) → (¬ (target = 2)) → (target ∈ ({1, 2, 4, 6} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({1, 2, 4, 6} : Finset (Fin 11))))
        (extra 1) limits1 excluded5 excluded13 excluded17
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 4 ∧ target ≠ 0 ∧ target ≠ 5) → (¬ (target = 1 ∨ target = 7 ∨ target = 9)) → (target = 2 ∨ target = 6) → (target ∈ ({1, 2, 4, 6} : Finset (Fin 11)) ↔ (4 : Fin 11) ∈ ({1, 2, 4, 6} : Finset (Fin 11))))
        (extra 4) limits4 excluded7 hvalue
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded24 : ¬ (extra 10 = 1) := by
    intro hvalue
    apply noGood
    refine ⟨{1, 2, 3, 6, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 0 ∧ target ≠ 1 ∧ target ≠ 2) → (¬ (target = 5 ∨ target = 9)) → (¬ (target = 3 ∨ target = 4 ∨ target = 8 ∨ target = 10)) → (¬ (target = 6)) → (target ∈ ({1, 2, 3, 6, 8, 10} : Finset (Fin 11)) ↔ (0 : Fin 11) ∈ ({1, 2, 3, 6, 8, 10} : Finset (Fin 11))))
        (extra 0) limits0 excluded10 excluded21 excluded22
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨4, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 10 ∧ target ≠ 4 ∧ target ≠ 5) → (¬ (target = 0 ∨ target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8)) → (target = 1) → (target ∈ ({1, 2, 3, 6, 8, 10} : Finset (Fin 11)) ↔ (10 : Fin 11) ∈ ({1, 2, 3, 6, 8, 10} : Finset (Fin 11))))
        (extra 10) limits10 excluded3 hvalue
  have excluded25 : ¬ (extra 5 = 1 ∨ extra 5 = 4) := by
    intro hvalue
    apply noGood
    refine ⟨{1, 2, 4, 5, 6}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 0 ∧ target ≠ 1 ∧ target ≠ 2) → (¬ (target = 5 ∨ target = 9)) → (¬ (target = 3 ∨ target = 4 ∨ target = 8 ∨ target = 10)) → (¬ (target = 6)) → (target ∈ ({1, 2, 4, 5, 6} : Finset (Fin 11)) ↔ (0 : Fin 11) ∈ ({1, 2, 4, 5, 6} : Finset (Fin 11))))
        (extra 0) limits0 excluded10 excluded21 excluded22
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (¬ (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (¬ (target = 0)) → (¬ (target = 2)) → (target ∈ ({1, 2, 4, 5, 6} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({1, 2, 4, 5, 6} : Finset (Fin 11))))
        (extra 1) limits1 excluded5 excluded13 excluded17
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 5 ∧ target ≠ 0 ∧ target ≠ 9) → (¬ (target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8 ∨ target = 10)) → (target = 1 ∨ target = 4) → (target ∈ ({1, 2, 4, 5, 6} : Finset (Fin 11)) ↔ (5 : Fin 11) ∈ ({1, 2, 4, 5, 6} : Finset (Fin 11))))
        (extra 5) limits5 excluded0 hvalue
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 10 ∧ target ≠ 4 ∧ target ≠ 5) → (¬ (target = 0 ∨ target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8)) → (¬ (target = 1)) → (target ∈ ({1, 2, 4, 5, 6} : Finset (Fin 11)) ↔ (10 : Fin 11) ∈ ({1, 2, 4, 5, 6} : Finset (Fin 11))))
        (extra 10) limits10 excluded3 excluded24
  have excluded26 : ¬ (extra 2 = 3 ∨ extra 2 = 8) := by
    intro hvalue
    apply noGood
    refine ⟨{2, 3, 5, 7, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (¬ (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (¬ (target = 0)) → (¬ (target = 2)) → (target ∈ ({2, 3, 5, 7, 8, 10} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({2, 3, 5, 7, 8, 10} : Finset (Fin 11))))
        (extra 1) limits1 excluded5 excluded13 excluded17
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 2 ∧ target ≠ 1 ∧ target ≠ 6) → (¬ (target = 0 ∨ target = 4 ∨ target = 5)) → (¬ (target = 7)) → (¬ (target = 10)) → (target = 3 ∨ target = 8) → (target ∈ ({2, 3, 5, 7, 8, 10} : Finset (Fin 11)) ↔ (2 : Fin 11) ∈ ({2, 3, 5, 7, 8, 10} : Finset (Fin 11))))
        (extra 2) limits2 excluded8 excluded12 excluded15 hvalue
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 5 ∧ target ≠ 0 ∧ target ≠ 9) → (¬ (target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8 ∨ target = 10)) → (¬ (target = 1 ∨ target = 4)) → (target ∈ ({2, 3, 5, 7, 8, 10} : Finset (Fin 11)) ↔ (5 : Fin 11) ∈ ({2, 3, 5, 7, 8, 10} : Finset (Fin 11))))
        (extra 5) limits5 excluded0 excluded25
    · exact Or.inl ⟨1, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  have excluded27 : ¬ (extra 1 = 4) := by
    intro hvalue
    apply noGood
    refine ⟨{2, 3, 5, 6, 7, 8, 10}, by decide, by decide, ?_⟩
    intro vertex
    fin_cases vertex
    · exact Or.inl ⟨1, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (¬ (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (¬ (target = 0)) → (¬ (target = 2)) → (target = 4) → (target ∈ ({2, 3, 5, 6, 7, 8, 10} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({2, 3, 5, 6, 7, 8, 10} : Finset (Fin 11))))
        (extra 1) limits1 excluded5 excluded13 excluded17 hvalue
    · exact Or.inl ⟨6, by decide, by decide⟩
    · exact Or.inl ⟨8, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · apply Or.inr
      exact (by decide : ∀ target : Fin 11, (target ≠ 5 ∧ target ≠ 0 ∧ target ≠ 9) → (¬ (target = 2 ∨ target = 3 ∨ target = 6 ∨ target = 8 ∨ target = 10)) → (¬ (target = 1 ∨ target = 4)) → (target ∈ ({2, 3, 5, 6, 7, 8, 10} : Finset (Fin 11)) ↔ (5 : Fin 11) ∈ ({2, 3, 5, 6, 7, 8, 10} : Finset (Fin 11))))
        (extra 5) limits5 excluded0 excluded25
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨3, by decide, by decide⟩
    · exact Or.inl ⟨10, by decide, by decide⟩
    · exact Or.inl ⟨0, by decide, by decide⟩
    · exact Or.inl ⟨5, by decide, by decide⟩
  apply noGood
  refine ⟨{1, 2, 6}, by decide, by decide, ?_⟩
  intro vertex
  fin_cases vertex
  · apply Or.inr
    exact (by decide : ∀ target : Fin 11, (target ≠ 0 ∧ target ≠ 1 ∧ target ≠ 2) → (¬ (target = 5 ∨ target = 9)) → (¬ (target = 3 ∨ target = 4 ∨ target = 8 ∨ target = 10)) → (¬ (target = 6)) → (target ∈ ({1, 2, 6} : Finset (Fin 11)) ↔ (0 : Fin 11) ∈ ({1, 2, 6} : Finset (Fin 11))))
      (extra 0) limits0 excluded10 excluded21 excluded22
  · apply Or.inr
    exact (by decide : ∀ target : Fin 11, (target ≠ 1 ∧ target ≠ 3 ∧ target ≠ 7) → (¬ (target = 5 ∨ target = 8 ∨ target = 9 ∨ target = 10)) → (¬ (target = 0)) → (¬ (target = 2)) → (¬ (target = 4)) → (target ∈ ({1, 2, 6} : Finset (Fin 11)) ↔ (1 : Fin 11) ∈ ({1, 2, 6} : Finset (Fin 11))))
      (extra 1) limits1 excluded5 excluded13 excluded17 excluded27
  · exact Or.inl ⟨1, by decide, by decide⟩
  · exact Or.inl ⟨4, by decide, by decide⟩
  · exact Or.inl ⟨0, by decide, by decide⟩
  · exact Or.inl ⟨0, by decide, by decide⟩
  · exact Or.inl ⟨1, by decide, by decide⟩
  · exact Or.inl ⟨3, by decide, by decide⟩
  · exact Or.inl ⟨4, by decide, by decide⟩
  · exact Or.inl ⟨0, by decide, by decide⟩
  · exact Or.inl ⟨4, by decide, by decide⟩

theorem good_walks (neighbors : List (List ℕ)) (extra : Fin 11 → Fin 11)
    (vertices : Finset (Fin 11)) (startMem : 2 ∈ vertices) (endNotMem : 9 ∉ vertices)
    (good : Good extra vertices)
    (baseEdges : ∀ vertex target : Fin 11, target ∈ base vertex → target.val ∈ neighbors.getD vertex.val [])
    (extraEdges : ∀ vertex : Fin 11, (extra vertex).val ∈ neighbors.getD vertex.val []) :
    ∃ path first : ℕ → ℕ, path 0 = 2 ∧ first 0 = 9 ∧
      (∀ time : ℕ, path (time + 1) ∈ neighbors.getD (path time) [] ∧
        first (time + 1) ∈ neighbors.getD (first time) []) ∧
      (∀ left right : ℕ, path left ≠ first right) := by
  classical
  have existsNext : ∀ vertex : Fin 11, ∃ target : Fin 11,
      (target ∈ base vertex ∨ target = extra vertex) ∧
        (target ∈ vertices ↔ vertex ∈ vertices) := by
    intro vertex
    rcases good vertex with fromBase | fromExtra
    · obtain ⟨target, member, sameColor⟩ := fromBase
      exact ⟨target, Or.inl member, sameColor⟩
    · exact ⟨extra vertex, Or.inr rfl, fromExtra⟩
  choose next nextSpec using existsNext
  have nextEdge (vertex : Fin 11) : (next vertex).val ∈ neighbors.getD vertex.val [] := by
    rcases (nextSpec vertex).1 with member | equal
    · exact baseEdges vertex (next vertex) member
    · simpa [equal] using extraEdges vertex
  have preserved (time : ℕ) (start : Fin 11) :
      ((next^[time]) start ∈ vertices ↔ start ∈ vertices) := by
    induction time with
    | zero => rfl
    | succ time inductionHypothesis =>
      rw [Function.iterate_succ_apply']
      exact ((nextSpec _).2).trans inductionHypothesis
  refine ⟨(fun time => ((next^[time]) 2).val), (fun time => ((next^[time]) 9).val), rfl, rfl, ?_, ?_⟩
  · intro time
    simp only [Function.iterate_succ_apply']
    exact ⟨nextEdge _, nextEdge _⟩
  · intro left right equal
    have leftMem := (preserved left 2).2 startMem
    have rightNotMem : (next^[right]) 9 ∉ vertices :=
      fun member => endNotMem ((preserved right 9).1 member)
    apply rightNotMem
    have sameVertex : (next^[left]) 2 = (next^[right]) 9 := Fin.ext equal
    exact sameVertex ▸ leftMem

end PEqualNP.Outside.L_lib_28805

open PEqualNP.Outside.L_lib_28805

theorem PEqualNP.Outside.L_lib_28805 : (let N : List (List ℕ) := [[1, 2], [3, 7], [1, 6], [4, 8], [0, 5], [0, 9], [1, 3], [3, 4], [4, 10], [0, 1], [4, 5]]
∀ M : List (List ℕ), M.length = 11 →
  (∀ v : ℕ, v < 11 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 11 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j)) := by
  dsimp
  intro neighbors hlength hgraph
  classical
  have row_eq (vertex : Fin 11) :
      (base vertex).map Fin.val =
        ([[1, 2], [3, 7], [1, 6], [4, 8], [0, 5], [0, 9], [1, 3], [3, 4], [4, 10], [0, 1], [4, 5]] : List (List ℕ)).getD vertex.val [] := by
    fin_cases vertex <;> rfl
  have row_card (vertex : Fin 11) : ((base vertex).map Fin.val).toFinset.card = 2 := by
    fin_cases vertex <;> decide
  have chooseExtra : ∀ vertex : Fin 11, ∃ target : Fin 11,
      target.val ∈ neighbors.getD vertex.val [] ∧ target ∉ base vertex := by
    intro vertex
    have degree := (hgraph vertex.val vertex.isLt).2.2
    have outside : ∃ target ∈ neighbors.getD vertex.val [], target ∉ (base vertex).map Fin.val := by
      by_contra missing
      push Not at missing
      have subset : (neighbors.getD vertex.val []).toFinset ⊆ ((base vertex).map Fin.val).toFinset := by
        intro target member
        exact List.mem_toFinset.mpr (missing target (List.mem_toFinset.mp member))
      have cardBound := Finset.card_le_card subset
      rw [row_card vertex] at cardBound
      omega
    obtain ⟨target, member, notBase⟩ := outside
    have targetBound := (hgraph vertex.val vertex.isLt).2.1 target member
    refine ⟨⟨target, targetBound.1⟩, member, ?_⟩
    intro baseMember
    apply notBase
    exact List.mem_map.mpr ⟨⟨target, targetBound.1⟩, baseMember, rfl⟩
  choose extra extraEdges extraNotBase using chooseExtra
  have extraAvoid : ∀ vertex : Fin 11, extra vertex ≠ vertex ∧ extra vertex ∉ base vertex := by
    intro vertex
    refine ⟨?_, extraNotBase vertex⟩
    intro equal
    have noLoop := ((hgraph vertex.val vertex.isLt).2.1 (extra vertex).val (extraEdges vertex)).2
    exact noLoop (congrArg Fin.val equal)
  obtain ⟨vertices, startMem, endNotMem, good⟩ := cover extra extraAvoid
  apply good_walks neighbors extra vertices startMem endNotMem good ?_ extraEdges
  intro vertex target member
  apply (hgraph vertex.val vertex.isLt).1 target.val
  rw [← row_eq vertex]
  exact List.mem_map.mpr ⟨target, member, rfl⟩
