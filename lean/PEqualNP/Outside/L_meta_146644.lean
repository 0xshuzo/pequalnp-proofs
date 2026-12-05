import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146644_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146644_aux

theorem PEqualNP.Outside.L_meta_146644 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259542122549564757 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146644_aux.witness, PEqualNP.Outside.L_meta_146644_aux.h_fan, by decide,
    by decide +kernel⟩
