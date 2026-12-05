import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170558_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [6, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170558_aux

theorem PEqualNP.Outside.L_meta_170558 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743021442501130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170558_aux.witness, PEqualNP.Outside.L_meta_170558_aux.h_fan, by decide,
    by decide +kernel⟩
