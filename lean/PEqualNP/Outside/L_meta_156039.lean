import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156039_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [0, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156039_aux

theorem PEqualNP.Outside.L_meta_156039 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574251775181455530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156039_aux.witness, PEqualNP.Outside.L_meta_156039_aux.h_fan, by decide,
    by decide +kernel⟩
