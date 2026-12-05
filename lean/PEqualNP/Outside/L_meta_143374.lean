import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143374_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.or, [7, 5]⟩
  ], 8⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143374_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143374 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072275667592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  exact ⟨PEqualNP.Outside.L_meta_143374_aux.witness, PEqualNP.Outside.L_meta_143374_aux.h_fan, by decide, by decide +kernel⟩
