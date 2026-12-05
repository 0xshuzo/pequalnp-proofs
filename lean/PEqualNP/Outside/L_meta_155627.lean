import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155627_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155627_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155627 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18197071959664163840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155627_aux.witness, PEqualNP.Outside.L_meta_155627_aux.h_fan, by decide +kernel, by decide +kernel⟩
