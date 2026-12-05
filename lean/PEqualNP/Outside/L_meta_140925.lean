import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140925

def witness140925 : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 8]⟩
  ], 9⟩

end PEqualNP.Outside.L_meta_140925

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_140925 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2449958197859975168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨PEqualNP.Outside.L_meta_140925.witness140925, ?_, ?_, ?_⟩
  · intro g hg
    simp [PEqualNP.Outside.L_meta_140925.witness140925] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide
  · first | decide | decide +kernel
