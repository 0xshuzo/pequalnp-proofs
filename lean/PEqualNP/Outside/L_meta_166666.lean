import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166666_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [9, 4]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166666_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_166666 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17579784609614786805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_166666_aux.witness, PEqualNP.Outside.L_meta_166666_aux.h_fan, by decide, by decide +kernel⟩
