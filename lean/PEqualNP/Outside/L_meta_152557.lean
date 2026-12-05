import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [6, 9]⟩,
    ⟨GateOp.and, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152557_aux

theorem PEqualNP.Outside.L_meta_152557 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818155222728576 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152557_aux.witness, PEqualNP.Outside.L_meta_152557_aux.h_fan, by decide,
    by decide +kernel⟩
