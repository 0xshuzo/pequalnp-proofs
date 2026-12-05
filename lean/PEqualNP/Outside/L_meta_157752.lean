import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157752_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [1, 2] },
      { op := GateOp.and, inputs := [4, 0] },
      { op := GateOp.not, inputs := [3] },
      { op := GateOp.and, inputs := [6, 0] },
      { op := GateOp.not, inputs := [7] },
      { op := GateOp.or, inputs := [9, 10] },
      { op := GateOp.and, inputs := [8, 11] }],
    output := 12 }

end PEqualNP.Outside.L_meta_157752_aux

theorem PEqualNP.Outside.L_meta_157752 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (59955265269989631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_157752_aux.circ, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157752_aux.circ]
  · decide
  · decide
