import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169735_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.and, [9, 0]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.and, [0, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169735_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169735 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791999077646336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169735_aux.witness, PEqualNP.Outside.L_meta_169735_aux.h_fan, by decide +kernel, by decide +kernel⟩
