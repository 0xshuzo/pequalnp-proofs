import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_155341 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463354647019695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨GateOp.not, [0]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [7, 3]⟩,
      ⟨GateOp.not, [8]⟩, ⟨GateOp.or, [9, 4]⟩], output := 10 }, ?_, ?_, ?_⟩
  · intro g hg
    simp at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by simp, by simp⟩
  · simp [Circuit.size]
  · intro x
    fin_cases x <;> decide
