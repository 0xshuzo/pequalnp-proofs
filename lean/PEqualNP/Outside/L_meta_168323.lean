import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168323_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.not, [11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168323_aux

theorem PEqualNP.Outside.L_meta_168323 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (506381209866549047 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168323_aux.witness, PEqualNP.Outside.L_meta_168323_aux.h_fan, by decide,
    by decide +kernel⟩
