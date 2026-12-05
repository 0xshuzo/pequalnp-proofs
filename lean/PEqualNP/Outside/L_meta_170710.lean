import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170710_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [3, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170710_aux

theorem PEqualNP.Outside.L_meta_170710 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375811297231240979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170710_aux.witness, PEqualNP.Outside.L_meta_170710_aux.h_fan, by decide,
    by decide +kernel⟩
