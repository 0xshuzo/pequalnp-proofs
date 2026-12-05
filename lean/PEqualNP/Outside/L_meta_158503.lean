import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158503_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [9, 6]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158503_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158503 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082422194431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158503_aux.witness, PEqualNP.Outside.L_meta_158503_aux.h_fan, by decide +kernel, by decide +kernel⟩
