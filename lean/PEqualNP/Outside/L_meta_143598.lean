import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143598_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143598_aux

theorem PEqualNP.Outside.L_meta_143598 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6125175870115086080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143598_aux.witness, PEqualNP.Outside.L_meta_143598_aux.h_fan, by decide,
    by decide +kernel⟩
