import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166646_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.and, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166646_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166646 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379190078427417804 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166646_aux.witness, PEqualNP.Outside.L_meta_166646_aux.h_fan, by decide +kernel, by decide +kernel⟩
