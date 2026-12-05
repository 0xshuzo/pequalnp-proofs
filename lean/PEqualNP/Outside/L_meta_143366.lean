import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143366_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [9, 4]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143366_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143366 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18436892453808439296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143366_aux.witness, PEqualNP.Outside.L_meta_143366_aux.h_fan, by decide, by decide +kernel⟩
