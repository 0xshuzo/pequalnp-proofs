import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168912_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168912_aux

theorem PEqualNP.Outside.L_meta_168912 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085142329355940659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168912_aux.witness, PEqualNP.Outside.L_meta_168912_aux.h_fan, by decide,
    by decide +kernel⟩
