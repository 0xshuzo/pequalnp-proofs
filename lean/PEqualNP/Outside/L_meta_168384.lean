import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168384_aux

theorem PEqualNP.Outside.L_meta_168384 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (864707685755391759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168384_aux.witness, PEqualNP.Outside.L_meta_168384_aux.h_fan, by decide,
    by decide +kernel⟩
