import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_159204 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444679916721056416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.or, [2, 6]⟩,
      ⟨GateOp.and, [7, 8]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [11, 10]⟩], output := 12 }, ?_, ?_, ?_⟩
  · intro g hg
    simp at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by simp, by simp⟩
  · simp [Circuit.size]
  · intro x
    fin_cases x <;> decide
