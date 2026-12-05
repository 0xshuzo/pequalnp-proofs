import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157604_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.and, [10, 2]⟩,
    ⟨GateOp.or, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157604_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_157604 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361412782719770864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_157604_aux.witness, PEqualNP.Outside.L_meta_157604_aux.h_fan, by decide, by decide +kernel⟩
