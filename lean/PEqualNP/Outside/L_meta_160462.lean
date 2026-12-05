import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160462_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_160462_aux

theorem PEqualNP.Outside.L_meta_160462 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684562567325426210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_160462_aux.witness, PEqualNP.Outside.L_meta_160462_aux.h_fan, by decide,
    by decide +kernel⟩
