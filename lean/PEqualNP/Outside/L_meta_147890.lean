import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147890_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [3, 2]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.and, [8, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147890_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147890 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383815232170 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147890_aux.witness, PEqualNP.Outside.L_meta_147890_aux.h_fan, by decide +kernel, by decide +kernel⟩
