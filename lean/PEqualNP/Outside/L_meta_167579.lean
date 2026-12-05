import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167579_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167579_aux

theorem PEqualNP.Outside.L_meta_167579 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1022217814254 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167579_aux.witness, PEqualNP.Outside.L_meta_167579_aux.h_fan, by decide,
    by decide +kernel⟩
