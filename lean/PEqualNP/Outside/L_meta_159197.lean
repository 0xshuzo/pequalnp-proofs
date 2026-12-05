import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159197_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.or, [11, 8]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159197_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462525718396927 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159197_aux.witness, PEqualNP.Outside.L_meta_159197_aux.h_fan, by decide +kernel, by decide +kernel⟩
