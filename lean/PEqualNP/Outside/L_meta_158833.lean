import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158833_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.and, [8, 2]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158833_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158833 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (255791103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158833_aux.witness, PEqualNP.Outside.L_meta_158833_aux.h_fan, by decide +kernel, by decide +kernel⟩
