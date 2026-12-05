import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166986_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [2, 11]⟩,
    ⟨GateOp.and, [9, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166986_aux

theorem PEqualNP.Outside.L_meta_166986 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689573991270513402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166986_aux.witness, PEqualNP.Outside.L_meta_166986_aux.h_fan, by decide,
    by decide +kernel⟩
