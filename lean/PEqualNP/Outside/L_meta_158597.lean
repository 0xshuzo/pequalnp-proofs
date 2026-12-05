import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158597_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.and, [10, 2]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158597_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158597 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641274979909824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158597_aux.witness, PEqualNP.Outside.L_meta_158597_aux.h_fan, by decide +kernel, by decide +kernel⟩
