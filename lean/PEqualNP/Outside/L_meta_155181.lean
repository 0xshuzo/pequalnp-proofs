import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155181_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [3, 1] },
      { op := GateOp.or, inputs := [6, 5] },
      { op := GateOp.or, inputs := [2, 1] },
      { op := GateOp.not, inputs := [8] },
      { op := GateOp.or, inputs := [7, 9] }],
    output := 10 }

end PEqualNP.Outside.L_meta_155181_aux

theorem PEqualNP.Outside.L_meta_155181 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072887717635 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_155181_aux.circ, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_155181_aux.circ]
  · decide
  · decide
