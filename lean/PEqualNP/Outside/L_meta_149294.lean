import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149294_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 3]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [7, 0]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [2, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149294_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149294 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723342345328915959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149294_aux.witness, PEqualNP.Outside.L_meta_149294_aux.h_fan, by decide +kernel, by decide +kernel⟩
