import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146697_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [3, 10]⟩,
    ⟨GateOp.or, [9, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146697_aux

theorem PEqualNP.Outside.L_meta_146697 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859129736192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146697_aux.witness, PEqualNP.Outside.L_meta_146697_aux.h_fan, by decide,
    by decide +kernel⟩
