import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142249_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.and, [7, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_142249_aux

theorem PEqualNP.Outside.L_meta_142249 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388849893965772 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_142249_aux.witness, PEqualNP.Outside.L_meta_142249_aux.h_fan, by decide,
    by decide +kernel⟩
