import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141378_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_141378_aux

theorem PEqualNP.Outside.L_meta_141378 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433980550169882864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_141378_aux.witness, PEqualNP.Outside.L_meta_141378_aux.h_fan, by decide,
    by decide +kernel⟩
