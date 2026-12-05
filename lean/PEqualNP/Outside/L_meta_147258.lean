import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 4]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147258_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147258 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881218757247565824 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147258_aux.witness, PEqualNP.Outside.L_meta_147258_aux.h_fan, by decide +kernel, by decide +kernel⟩
