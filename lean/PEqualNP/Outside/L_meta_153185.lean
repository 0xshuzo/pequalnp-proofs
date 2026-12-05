import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153185_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.and, [4, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153185_aux

theorem PEqualNP.Outside.L_meta_153185 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577065794972549120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153185_aux.witness, PEqualNP.Outside.L_meta_153185_aux.h_fan, by decide,
    by decide +kernel⟩
