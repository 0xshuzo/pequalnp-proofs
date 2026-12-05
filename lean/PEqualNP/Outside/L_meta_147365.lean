import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147365_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147365_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_147365 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389322298244140803 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_147365_aux.witness, PEqualNP.Outside.L_meta_147365_aux.h_fan, by decide, by decide +kernel⟩
