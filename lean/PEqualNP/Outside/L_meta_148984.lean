import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148984_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.or, [5, 2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.and, [10, 6]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_148984_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148984 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993375066517696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_148984_aux.witness, PEqualNP.Outside.L_meta_148984_aux.h_fan, by decide +kernel, by decide +kernel⟩
