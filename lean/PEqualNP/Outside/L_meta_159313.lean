import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159313_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [4, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [7, 0]⟩,
    ⟨GateOp.and, [10, 5]⟩,
    ⟨GateOp.or, [9, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159313_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159313 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336333737066495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159313_aux.witness, PEqualNP.Outside.L_meta_159313_aux.h_fan, by decide +kernel, by decide +kernel⟩
