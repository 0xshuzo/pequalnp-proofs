import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158841_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158841_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158841 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19421794872393733 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158841_aux.witness, PEqualNP.Outside.L_meta_158841_aux.h_fan, by decide +kernel, by decide +kernel⟩
