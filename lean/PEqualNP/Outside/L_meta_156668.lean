import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156668_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [10, 8]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156668_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156668 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348813883899919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156668_aux.witness, PEqualNP.Outside.L_meta_156668_aux.h_fan, by decide +kernel, by decide +kernel⟩
