import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146290_aux

theorem PEqualNP.Outside.L_meta_146290 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071416708949 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146290_aux.witness, PEqualNP.Outside.L_meta_146290_aux.h_fan, by decide,
    by decide +kernel⟩
