import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160879

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 0]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_160879

theorem PEqualNP.Outside.L_meta_160879 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102593110126383 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_160879.witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.Outside.L_meta_160879.witness, PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
