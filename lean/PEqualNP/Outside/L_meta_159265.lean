import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159265_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.and, [10, 9]⟩,
    ⟨GateOp.or, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159265_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159265 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249977906279787008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159265_aux.witness, PEqualNP.Outside.L_meta_159265_aux.h_fan, by decide +kernel, by decide +kernel⟩
