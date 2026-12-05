import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147220_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 1]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147220_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147220 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398743209960634231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147220_aux.witness, PEqualNP.Outside.L_meta_147220_aux.h_fan, by decide +kernel, by decide +kernel⟩
