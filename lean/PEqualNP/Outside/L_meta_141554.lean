import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141554_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_141554_aux

theorem PEqualNP.Outside.L_meta_141554 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2155905152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_141554_aux.witness, PEqualNP.Outside.L_meta_141554_aux.h_fan, by decide,
    by decide +kernel⟩
