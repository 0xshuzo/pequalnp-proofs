import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.or, [9, 6]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166539_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166539 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14956401104081899279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166539_aux.witness, PEqualNP.Outside.L_meta_166539_aux.h_fan, by decide +kernel, by decide +kernel⟩
