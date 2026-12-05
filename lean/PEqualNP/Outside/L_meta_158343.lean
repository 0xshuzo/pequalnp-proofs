import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158343_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 0]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.or, [5, 1]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158343_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158343 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073708436716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158343_aux.witness, PEqualNP.Outside.L_meta_158343_aux.h_fan, by decide +kernel, by decide +kernel⟩
