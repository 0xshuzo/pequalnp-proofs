import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159895_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159895_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159895 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289360691352044544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159895_aux.witness, PEqualNP.Outside.L_meta_159895_aux.h_fan, by decide +kernel, by decide +kernel⟩
