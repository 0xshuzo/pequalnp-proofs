import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158824_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [7, 10]⟩,
    ⟨GateOp.or, [1, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158824_aux

theorem PEqualNP.Outside.L_meta_158824 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258969738476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158824_aux.witness, PEqualNP.Outside.L_meta_158824_aux.h_fan, by decide,
    by decide +kernel⟩
