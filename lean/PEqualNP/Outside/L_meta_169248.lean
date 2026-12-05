import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169248_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169248_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169248 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709503743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_169248_aux.witness, PEqualNP.Outside.L_meta_169248_aux.h_fan, by decide, by decide +kernel⟩
