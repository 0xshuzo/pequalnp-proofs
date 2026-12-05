import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170917_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 2]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [8, 4]⟩,
    ⟨GateOp.and, [9, 7]⟩,
    ⟨GateOp.or, [10, 0]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170917_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170917 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215760175561616042 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170917_aux.witness, PEqualNP.Outside.L_meta_170917_aux.h_fan, by decide +kernel, by decide +kernel⟩
