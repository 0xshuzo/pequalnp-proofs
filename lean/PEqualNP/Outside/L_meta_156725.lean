import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156725_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [11, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156725_aux

theorem PEqualNP.Outside.L_meta_156725 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9184950116261789559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156725_aux.witness, PEqualNP.Outside.L_meta_156725_aux.h_fan, by decide,
    by decide +kernel⟩
