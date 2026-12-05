import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167956_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [7, 7]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [9, 8]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.or, [11, 10]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167956_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167956 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250002920166179008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167956_aux.witness, PEqualNP.Outside.L_meta_167956_aux.h_fan, by decide +kernel, by decide +kernel⟩
