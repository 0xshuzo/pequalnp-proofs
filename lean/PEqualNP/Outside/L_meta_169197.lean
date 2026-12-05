import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169197_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [5, 4]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.or, [1, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169197_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451480948539374 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169197_aux.witness, PEqualNP.Outside.L_meta_169197_aux.h_fan, by decide +kernel, by decide +kernel⟩
