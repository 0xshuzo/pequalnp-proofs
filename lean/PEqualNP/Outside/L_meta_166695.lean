import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166695_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [6, 9]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166695_aux

theorem PEqualNP.Outside.L_meta_166695 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152641125115166960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166695_aux.witness, PEqualNP.Outside.L_meta_166695_aux.h_fan, by decide,
    by decide +kernel⟩
