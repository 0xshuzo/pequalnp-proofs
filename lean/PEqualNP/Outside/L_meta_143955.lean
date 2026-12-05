import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143955_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [6, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143955_aux

theorem PEqualNP.Outside.L_meta_143955 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776119076945920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143955_aux.witness, PEqualNP.Outside.L_meta_143955_aux.h_fan, by decide,
    by decide +kernel⟩
