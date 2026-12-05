import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158728_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158728_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158728 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948672715885711701 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158728_aux.witness, PEqualNP.Outside.L_meta_158728_aux.h_fan, by decide +kernel, by decide +kernel⟩
