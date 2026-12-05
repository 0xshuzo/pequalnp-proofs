import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148185

def wit : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [
    { op := .and, inputs := [3, 0] },
    { op := .not, inputs := [2] },
    { op := .or, inputs := [7, 5] },
    { op := .or, inputs := [8, 1] },
    { op := .and, inputs := [9, 6] }
  ]
  output := 10

end PEqualNP.Outside.L_meta_148185

theorem PEqualNP.Outside.L_meta_148185 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977905739762176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_148185.wit, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_148185.wit]
  · decide
  · intro x
    revert x
    decide
