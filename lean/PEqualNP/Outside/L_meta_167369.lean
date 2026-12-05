import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167369_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [5, 0]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 3]⟩,
    ⟨GateOp.or, [9, 2]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167369_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167369 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481155178992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167369_aux.witness, PEqualNP.Outside.L_meta_167369_aux.h_fan, by decide +kernel, by decide +kernel⟩
