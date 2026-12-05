import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150898_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [6, 2]⟩,
    ⟨GateOp.and, [9, 8]⟩,
    ⟨GateOp.or, [10, 4]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150898_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150898 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446550907555348560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150898_aux.witness, PEqualNP.Outside.L_meta_150898_aux.h_fan, by decide +kernel, by decide +kernel⟩
