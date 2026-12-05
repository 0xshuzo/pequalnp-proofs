import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170932_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 3]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.and, [4, 3]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.or, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170932_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170932 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18428994386915279040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170932_aux.witness, PEqualNP.Outside.L_meta_170932_aux.h_fan, by decide +kernel, by decide +kernel⟩
