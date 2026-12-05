import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169390_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [10, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [11, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169390_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (737182964176846848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169390_aux.witness, PEqualNP.Outside.L_meta_169390_aux.h_fan, by decide +kernel, by decide +kernel⟩
