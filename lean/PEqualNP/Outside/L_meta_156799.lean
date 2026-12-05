import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156799_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [3, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156799_aux

theorem PEqualNP.Outside.L_meta_156799 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048490786570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156799_aux.witness, PEqualNP.Outside.L_meta_156799_aux.h_fan, by decide,
    by decide +kernel⟩
