import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149055_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.or, [9, 1]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149055_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149055 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395829788691660 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149055_aux.witness, PEqualNP.Outside.L_meta_149055_aux.h_fan, by decide +kernel, by decide +kernel⟩
