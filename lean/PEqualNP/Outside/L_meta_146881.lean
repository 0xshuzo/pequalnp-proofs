import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146881_aux

theorem PEqualNP.Outside.L_meta_146881 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1886388224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146881_aux.witness, PEqualNP.Outside.L_meta_146881_aux.h_fan, by decide,
    by decide +kernel⟩
