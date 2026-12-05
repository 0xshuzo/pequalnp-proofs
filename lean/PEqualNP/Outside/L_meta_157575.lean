import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157575_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157575_aux

theorem PEqualNP.Outside.L_meta_157575 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (845301103657164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157575_aux.witness, PEqualNP.Outside.L_meta_157575_aux.h_fan, by decide,
    by decide +kernel⟩
