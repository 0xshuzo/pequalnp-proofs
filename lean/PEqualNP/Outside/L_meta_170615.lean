import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170615_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [9, 8]⟩,
    ⟨GateOp.and, [0, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170615_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170615 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379620864136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170615_aux.witness, PEqualNP.Outside.L_meta_170615_aux.h_fan, by decide +kernel, by decide +kernel⟩
