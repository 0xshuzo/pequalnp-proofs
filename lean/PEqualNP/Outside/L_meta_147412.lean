import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147412_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147412_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147412 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743837486350080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147412_aux.witness, PEqualNP.Outside.L_meta_147412_aux.h_fan, by decide +kernel, by decide +kernel⟩
