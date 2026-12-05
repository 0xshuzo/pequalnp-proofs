import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170627_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.and, [3, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170627_aux

theorem PEqualNP.Outside.L_meta_170627 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610271373856645120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170627_aux.witness, PEqualNP.Outside.L_meta_170627_aux.h_fan, by decide,
    by decide +kernel⟩
