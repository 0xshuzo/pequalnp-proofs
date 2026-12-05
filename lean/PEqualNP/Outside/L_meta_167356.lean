import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167356_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [9, 4]⟩,
    ⟨GateOp.and, [10, 5]⟩,
    ⟨GateOp.or, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167356_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_167356 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446496816737288192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_167356_aux.witness, PEqualNP.Outside.L_meta_167356_aux.h_fan, by decide, by decide +kernel⟩
