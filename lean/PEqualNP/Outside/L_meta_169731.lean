import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169731_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169731_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169731 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699765679834271488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169731_aux.witness, PEqualNP.Outside.L_meta_169731_aux.h_fan, by decide +kernel, by decide +kernel⟩
