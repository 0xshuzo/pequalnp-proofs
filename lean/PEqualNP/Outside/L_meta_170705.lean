import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170705_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [4, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170705_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170705 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107604037651333120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170705_aux.witness, PEqualNP.Outside.L_meta_170705_aux.h_fan, by decide +kernel, by decide +kernel⟩
