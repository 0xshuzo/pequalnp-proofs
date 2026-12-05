import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168422_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [9, 4]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168422_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_168422 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470687379285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168422_aux.witness, PEqualNP.Outside.L_meta_168422_aux.h_fan, by decide, by decide +kernel⟩
