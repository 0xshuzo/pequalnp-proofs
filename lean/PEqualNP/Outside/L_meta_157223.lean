import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157223_aux

theorem PEqualNP.Outside.L_meta_157223 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708564173152024439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157223_aux.witness, PEqualNP.Outside.L_meta_157223_aux.h_fan, by decide,
    by decide +kernel⟩
