import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157249_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157249_aux

theorem PEqualNP.Outside.L_meta_157249 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (855650304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157249_aux.witness, PEqualNP.Outside.L_meta_157249_aux.h_fan, by decide,
    by decide +kernel⟩
