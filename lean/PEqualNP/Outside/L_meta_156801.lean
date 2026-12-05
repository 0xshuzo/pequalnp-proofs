import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156801_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [1, 3] },
      { op := GateOp.or, inputs := [6, 2] },
      { op := GateOp.not, inputs := [7] },
      { op := GateOp.or, inputs := [8, 5] },
      { op := GateOp.and, inputs := [9, 0] }],
    output := 10 }

end PEqualNP.Outside.L_meta_156801_aux

theorem PEqualNP.Outside.L_meta_156801 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379609853954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_156801_aux.circ, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156801_aux.circ]
  · decide
  · decide
