import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153404_aux

theorem PEqualNP.Outside.L_meta_153404 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302063723906861064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153404_aux.witness, PEqualNP.Outside.L_meta_153404_aux.h_fan, by decide,
    by decide +kernel⟩
