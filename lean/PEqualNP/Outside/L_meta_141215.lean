import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141215_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_141215_aux

theorem PEqualNP.Outside.L_meta_141215 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703959210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_141215_aux.witness, PEqualNP.Outside.L_meta_141215_aux.h_fan, by decide,
    by decide +kernel⟩
