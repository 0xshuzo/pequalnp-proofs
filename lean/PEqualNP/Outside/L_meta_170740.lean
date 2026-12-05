import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170740_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [7, 9]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170740_aux

theorem PEqualNP.Outside.L_meta_170740 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073709486255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170740_aux.witness, PEqualNP.Outside.L_meta_170740_aux.h_fan, by decide,
    by decide +kernel⟩
