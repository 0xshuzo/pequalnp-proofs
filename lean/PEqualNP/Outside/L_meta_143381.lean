import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143381_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.and, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143381_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143381 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529215046068469760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143381_aux.witness, PEqualNP.Outside.L_meta_143381_aux.h_fan, by decide, by decide +kernel⟩
