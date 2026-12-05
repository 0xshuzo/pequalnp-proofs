import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164652_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [3, 1]⟩,
    ⟨GateOp.and, [0, 0]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [10, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164652_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164652 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958926005762794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164652_aux.witness, PEqualNP.Outside.L_meta_164652_aux.h_fan, by decide +kernel, by decide +kernel⟩
