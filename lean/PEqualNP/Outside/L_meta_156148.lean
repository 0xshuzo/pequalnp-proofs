import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156148_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [9, 5]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156148_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_156148 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611545280939032575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_156148_aux.witness, PEqualNP.Outside.L_meta_156148_aux.h_fan, by decide, by decide +kernel⟩
