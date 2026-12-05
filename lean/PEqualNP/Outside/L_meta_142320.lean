import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142320_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [1, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_142320_aux

theorem PEqualNP.Outside.L_meta_142320 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063273452553424076 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_142320_aux.witness, PEqualNP.Outside.L_meta_142320_aux.h_fan, by decide,
    by decide +kernel⟩
