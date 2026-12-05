import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158461_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [7, 6]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.and, [9, 4]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158461_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158461 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462598934167552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158461_aux.witness, PEqualNP.Outside.L_meta_158461_aux.h_fan, by decide +kernel, by decide +kernel⟩
