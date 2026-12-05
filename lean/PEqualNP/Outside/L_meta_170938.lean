import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170938_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [7, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170938_aux

theorem PEqualNP.Outside.L_meta_170938 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216848546044217480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170938_aux.witness, PEqualNP.Outside.L_meta_170938_aux.h_fan, by decide,
    by decide +kernel⟩
