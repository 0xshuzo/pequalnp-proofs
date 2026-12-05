import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142718_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_142718_aux

theorem PEqualNP.Outside.L_meta_142718 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (84870415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_142718_aux.witness, PEqualNP.Outside.L_meta_142718_aux.h_fan, by decide,
    by decide +kernel⟩
