import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150484_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [9, 2]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.not, [11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150484_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150484 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508757220269228031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150484_aux.witness, PEqualNP.Outside.L_meta_150484_aux.h_fan, by decide +kernel, by decide +kernel⟩
