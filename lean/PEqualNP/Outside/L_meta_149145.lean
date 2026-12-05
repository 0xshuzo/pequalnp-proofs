import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149145_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [7, 5]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149145_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149145 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72620543991349247 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149145_aux.witness, PEqualNP.Outside.L_meta_149145_aux.h_fan, by decide +kernel, by decide +kernel⟩
