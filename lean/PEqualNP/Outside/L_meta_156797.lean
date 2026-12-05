import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156797_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [
      { op := GateOp.not, inputs := [3] },
      { op := GateOp.and, inputs := [3, 5] },
      { op := GateOp.or, inputs := [7, 4] },
      { op := GateOp.or, inputs := [6, 0] },
      { op := GateOp.or, inputs := [8, 9] },
      { op := GateOp.and, inputs := [10, 1] }],
    output := 11 }

end PEqualNP.Outside.L_meta_156797_aux

theorem PEqualNP.Outside.L_meta_156797 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967623884 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_156797_aux.circ, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_156797_aux.circ]
  · decide
  · decide
