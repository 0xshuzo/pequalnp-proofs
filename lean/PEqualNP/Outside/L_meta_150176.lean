import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150176_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [9, 1]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150176_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_150176 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225176545446924 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_150176_aux.witness, PEqualNP.Outside.L_meta_150176_aux.h_fan, by decide, by decide +kernel⟩
