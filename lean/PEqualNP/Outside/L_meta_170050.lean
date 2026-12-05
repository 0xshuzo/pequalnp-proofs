import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170050_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170050_aux

theorem PEqualNP.Outside.L_meta_170050 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297827183449778346 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170050_aux.witness, PEqualNP.Outside.L_meta_170050_aux.h_fan, by decide,
    by decide +kernel⟩
