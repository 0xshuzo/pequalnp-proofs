import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164629_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [8, 6]⟩,
    ⟨GateOp.and, [9, 4]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164629_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164629 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489125309763747840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164629_aux.witness, PEqualNP.Outside.L_meta_164629_aux.h_fan, by decide +kernel, by decide +kernel⟩
