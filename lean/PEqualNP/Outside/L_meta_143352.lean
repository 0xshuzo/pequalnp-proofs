import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143352_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 0]⟩,
    ⟨GateOp.or, [9, 5]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143352_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143352 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414584354 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143352_aux.witness, PEqualNP.Outside.L_meta_143352_aux.h_fan, by decide, by decide +kernel⟩
