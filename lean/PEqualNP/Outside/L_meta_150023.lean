import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150023_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150023_aux

theorem PEqualNP.Outside.L_meta_150023 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15996748490172487167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150023_aux.witness, PEqualNP.Outside.L_meta_150023_aux.h_fan, by decide,
    by decide +kernel⟩
