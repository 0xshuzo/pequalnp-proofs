import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157484_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157484_aux

theorem PEqualNP.Outside.L_meta_157484 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17357137812790493376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157484_aux.witness, PEqualNP.Outside.L_meta_157484_aux.h_fan, by decide,
    by decide +kernel⟩
