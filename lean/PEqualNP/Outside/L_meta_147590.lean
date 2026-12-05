import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147590_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 4]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147590_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147590 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398892597513158655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147590_aux.witness, PEqualNP.Outside.L_meta_147590_aux.h_fan, by decide +kernel, by decide +kernel⟩
