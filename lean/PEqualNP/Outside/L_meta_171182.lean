import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171182_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.not, [11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_171182_aux

theorem PEqualNP.Outside.L_meta_171182 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16557957971967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_171182_aux.witness, PEqualNP.Outside.L_meta_171182_aux.h_fan, by decide,
    by decide +kernel⟩
