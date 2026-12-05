import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156752_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156752_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156752 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1465866079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156752_aux.witness, PEqualNP.Outside.L_meta_156752_aux.h_fan, by decide +kernel, by decide +kernel⟩
