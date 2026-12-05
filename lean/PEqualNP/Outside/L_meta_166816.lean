import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166816_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.and, [9, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166816_aux

theorem PEqualNP.Outside.L_meta_166816 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395964110451488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166816_aux.witness, PEqualNP.Outside.L_meta_166816_aux.h_fan, by decide,
    by decide +kernel⟩
