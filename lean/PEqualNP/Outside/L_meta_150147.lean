import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150147_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 0]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [1, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150147_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150147 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14721366461940288716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150147_aux.witness, PEqualNP.Outside.L_meta_150147_aux.h_fan, by decide +kernel, by decide +kernel⟩
