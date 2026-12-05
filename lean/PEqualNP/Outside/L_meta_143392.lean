import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143392 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421990479003903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [4] },
    { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 1] },
    { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [3] },
    { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 7] }], output := 9 } :
    PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel
