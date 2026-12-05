import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155870_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [8, 2]⟩,
    ⟨GateOp.or, [9, 0]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155870_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155870 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18066958167383390906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155870_aux.witness, PEqualNP.Outside.L_meta_155870_aux.h_fan, by decide +kernel, by decide +kernel⟩
