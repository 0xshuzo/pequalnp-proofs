import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168447_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168447_aux

theorem PEqualNP.Outside.L_meta_168447 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027742880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168447_aux.witness, PEqualNP.Outside.L_meta_168447_aux.h_fan, by decide,
    by decide +kernel⟩
