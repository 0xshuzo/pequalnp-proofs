import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.or, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147167_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147167 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709547242 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147167_aux.witness, PEqualNP.Outside.L_meta_147167_aux.h_fan, by decide +kernel, by decide +kernel⟩
