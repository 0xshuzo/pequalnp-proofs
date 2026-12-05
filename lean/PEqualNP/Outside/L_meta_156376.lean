import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156376_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 3]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.and, [4, 0]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156376_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156376 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12143956397495156736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156376_aux.witness, PEqualNP.Outside.L_meta_156376_aux.h_fan, by decide +kernel, by decide +kernel⟩
