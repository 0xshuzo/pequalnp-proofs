import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143847_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [1, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143847_aux

theorem PEqualNP.Outside.L_meta_143847 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757184152735059148 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143847_aux.witness, PEqualNP.Outside.L_meta_143847_aux.h_fan, by decide,
    by decide +kernel⟩
