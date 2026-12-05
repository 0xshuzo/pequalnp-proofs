import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146622_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146622_aux

theorem PEqualNP.Outside.L_meta_146622 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (167772160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146622_aux.witness, PEqualNP.Outside.L_meta_146622_aux.h_fan, by decide,
    by decide +kernel⟩
