import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169917_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.and, [7, 4]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.or, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169917_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169917 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10015874727425313023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169917_aux.witness, PEqualNP.Outside.L_meta_169917_aux.h_fan, by decide, by decide +kernel⟩
