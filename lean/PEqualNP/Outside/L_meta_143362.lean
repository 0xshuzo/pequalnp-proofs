import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143362_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.and, [7, 5]⟩
  ], 8⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143362_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213825698693120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143362_aux.witness, PEqualNP.Outside.L_meta_143362_aux.h_fan, by decide, by decide +kernel⟩
