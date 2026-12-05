import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [7, 10]⟩,
    ⟨GateOp.and, [6, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168410_aux

theorem PEqualNP.Outside.L_meta_168410 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4923916827594409028 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168410_aux.witness, PEqualNP.Outside.L_meta_168410_aux.h_fan, by decide,
    by decide +kernel⟩
