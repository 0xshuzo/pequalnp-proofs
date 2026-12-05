import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [9, 5]⟩,
    ⟨GateOp.and, [7, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164918_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164918 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081711646918836224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164918_aux.witness, PEqualNP.Outside.L_meta_164918_aux.h_fan, by decide +kernel, by decide +kernel⟩
