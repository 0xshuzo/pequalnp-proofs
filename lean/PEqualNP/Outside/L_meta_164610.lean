import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164610_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 2]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164610_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164610 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (265031628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164610_aux.witness, PEqualNP.Outside.L_meta_164610_aux.h_fan, by decide +kernel, by decide +kernel⟩
