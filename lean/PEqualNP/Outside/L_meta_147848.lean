import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147848_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [9, 1]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147848_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147848 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709354956 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147848_aux.witness, PEqualNP.Outside.L_meta_147848_aux.h_fan, by decide +kernel, by decide +kernel⟩
