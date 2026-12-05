import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170168_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.not, [10]⟩,
    ⟨GateOp.or, [9, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170168_aux

theorem PEqualNP.Outside.L_meta_170168 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446708886653067263 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170168_aux.witness, PEqualNP.Outside.L_meta_170168_aux.h_fan, by decide,
    by decide +kernel⟩
