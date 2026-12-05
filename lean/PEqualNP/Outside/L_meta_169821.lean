import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169821_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [10, 0]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169821_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169821 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13817043655694729151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169821_aux.witness, PEqualNP.Outside.L_meta_169821_aux.h_fan, by decide +kernel, by decide +kernel⟩
