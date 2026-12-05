import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151554_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [4, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151554_aux

theorem PEqualNP.Outside.L_meta_151554 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446500716567571114 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151554_aux.witness, PEqualNP.Outside.L_meta_151554_aux.h_fan, by decide,
    by decide +kernel⟩
