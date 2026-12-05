import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146704_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [7, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146704_aux

theorem PEqualNP.Outside.L_meta_146704 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966857999974400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146704_aux.witness, PEqualNP.Outside.L_meta_146704_aux.h_fan, by decide,
    by decide +kernel⟩
