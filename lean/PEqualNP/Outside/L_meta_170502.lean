import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170502_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [8, 3]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170502_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170502 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10304393181881434111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170502_aux.witness, PEqualNP.Outside.L_meta_170502_aux.h_fan, by decide +kernel, by decide +kernel⟩
