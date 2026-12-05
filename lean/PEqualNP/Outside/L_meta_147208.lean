import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147208_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 7]⟩,
    ⟨GateOp.or, [2, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147208_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147208 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17362502463167656176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147208_aux.witness, PEqualNP.Outside.L_meta_147208_aux.h_fan, by decide +kernel, by decide +kernel⟩
