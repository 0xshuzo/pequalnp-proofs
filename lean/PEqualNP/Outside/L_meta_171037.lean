import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171037_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_171037_aux

theorem PEqualNP.Outside.L_meta_171037 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746714511084565503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_171037_aux.witness, PEqualNP.Outside.L_meta_171037_aux.h_fan, by decide,
    by decide +kernel⟩
