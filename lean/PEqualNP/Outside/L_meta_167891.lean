import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167891_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167891_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167891 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670568436485324 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167891_aux.witness, PEqualNP.Outside.L_meta_167891_aux.h_fan, by decide +kernel, by decide +kernel⟩
