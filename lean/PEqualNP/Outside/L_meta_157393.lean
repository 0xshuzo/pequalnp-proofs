import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157393_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 2]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157393_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889318700709860693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157393_aux.witness, PEqualNP.Outside.L_meta_157393_aux.h_fan, by decide +kernel, by decide +kernel⟩
