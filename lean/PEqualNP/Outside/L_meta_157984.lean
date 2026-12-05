import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157984_aux

open PEqualNP.CircuitLowerBounds

def circ : Circuit :=
  { gates := [
      { op := GateOp.and, inputs := [5, 3] },
      { op := GateOp.and, inputs := [6, 5] },
      { op := GateOp.or, inputs := [4, 7] },
      { op := GateOp.and, inputs := [8, 2] },
      { op := GateOp.or, inputs := [9, 0] }],
    output := 10 }

end PEqualNP.Outside.L_meta_157984_aux

theorem PEqualNP.Outside.L_meta_157984 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085042865921764010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_157984_aux.circ, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_157984_aux.circ]
  · decide
  · decide
