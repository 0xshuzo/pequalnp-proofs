import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156158_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.and, [7, 9]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [10, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156158_aux

theorem PEqualNP.Outside.L_meta_156158 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9443911046265799439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156158_aux.witness, PEqualNP.Outside.L_meta_156158_aux.h_fan, by decide,
    by decide +kernel⟩
