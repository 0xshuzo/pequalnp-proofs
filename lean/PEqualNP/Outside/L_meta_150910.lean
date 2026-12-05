import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150910_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150910_aux

theorem PEqualNP.Outside.L_meta_150910 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8598910272374075472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150910_aux.witness, PEqualNP.Outside.L_meta_150910_aux.h_fan, by decide,
    by decide +kernel⟩
