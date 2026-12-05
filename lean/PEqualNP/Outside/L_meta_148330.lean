import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148330_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_148330_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148330 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573990428363980 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_148330_aux.witness, PEqualNP.Outside.L_meta_148330_aux.h_fan, by decide +kernel, by decide +kernel⟩
