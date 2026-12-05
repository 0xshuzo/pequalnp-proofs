import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 3]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168168_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168168 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47851478475901064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168168_aux.witness, PEqualNP.Outside.L_meta_168168_aux.h_fan, by decide +kernel, by decide +kernel⟩
