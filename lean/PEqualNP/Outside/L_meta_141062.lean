import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141062_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_141062_aux

theorem PEqualNP.Outside.L_meta_141062 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288071586141437952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_141062_aux.witness, PEqualNP.Outside.L_meta_141062_aux.h_fan, by decide,
    by decide +kernel⟩
