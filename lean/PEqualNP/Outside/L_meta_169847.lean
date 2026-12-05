import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169847_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [3, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169847_aux

theorem PEqualNP.Outside.L_meta_169847 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432387754677305096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169847_aux.witness, PEqualNP.Outside.L_meta_169847_aux.h_fan, by decide,
    by decide +kernel⟩
