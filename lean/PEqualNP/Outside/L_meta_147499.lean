import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147499_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 0]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147499_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147499 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574813994990567424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147499_aux.witness, PEqualNP.Outside.L_meta_147499_aux.h_fan, by decide +kernel, by decide +kernel⟩
