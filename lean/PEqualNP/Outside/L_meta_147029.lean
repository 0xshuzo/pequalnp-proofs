import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147029_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147029_aux

theorem PEqualNP.Outside.L_meta_147029 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677093273760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147029_aux.witness, PEqualNP.Outside.L_meta_147029_aux.h_fan, by decide,
    by decide +kernel⟩
