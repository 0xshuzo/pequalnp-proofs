import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149146_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149146_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24205748491124480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149146_aux.witness, PEqualNP.Outside.L_meta_149146_aux.h_fan, by decide +kernel, by decide +kernel⟩
