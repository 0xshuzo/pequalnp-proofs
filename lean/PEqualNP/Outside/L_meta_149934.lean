import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149934_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [8, 2]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149934_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149934 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266425361137660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149934_aux.witness, PEqualNP.Outside.L_meta_149934_aux.h_fan, by decide +kernel, by decide +kernel⟩
