import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152435_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [11, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152435_aux

theorem PEqualNP.Outside.L_meta_152435 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289369526032662527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152435_aux.witness, PEqualNP.Outside.L_meta_152435_aux.h_fan, by decide,
    by decide +kernel⟩
