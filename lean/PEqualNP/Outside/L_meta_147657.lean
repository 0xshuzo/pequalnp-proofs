import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147657_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147657_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147657 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1440892396014403583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147657_aux.witness, PEqualNP.Outside.L_meta_147657_aux.h_fan, by decide +kernel, by decide +kernel⟩
