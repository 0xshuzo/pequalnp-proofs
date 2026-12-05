import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169763_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [6, 4]⟩,
    ⟨GateOp.and, [7, 0]⟩,
    ⟨GateOp.or, [8, 3]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169763_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169763 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422817648416587530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169763_aux.witness, PEqualNP.Outside.L_meta_169763_aux.h_fan, by decide, by decide +kernel⟩
