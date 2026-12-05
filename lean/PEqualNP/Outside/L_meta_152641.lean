import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152641_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152641_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_152641 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16861477007727263744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_152641_aux.witness, PEqualNP.Outside.L_meta_152641_aux.h_fan, by decide, by decide +kernel⟩
