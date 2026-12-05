import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143360_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.or, [8, 1]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143360_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143360 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554923736268 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143360_aux.witness, PEqualNP.Outside.L_meta_143360_aux.h_fan, by decide, by decide +kernel⟩
