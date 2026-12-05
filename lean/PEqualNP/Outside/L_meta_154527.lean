import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154527_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154527_aux

theorem PEqualNP.Outside.L_meta_154527 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360569440955334655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_154527_aux.witness, PEqualNP.Outside.L_meta_154527_aux.h_fan, by decide,
    by decide +kernel⟩
