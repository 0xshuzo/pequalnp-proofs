import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142444_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_142444_aux

theorem PEqualNP.Outside.L_meta_142444 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967950353367040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_142444_aux.witness, PEqualNP.Outside.L_meta_142444_aux.h_fan, by decide,
    by decide +kernel⟩
