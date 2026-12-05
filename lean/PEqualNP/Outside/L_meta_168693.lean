import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168693_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [3, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168693_aux

theorem PEqualNP.Outside.L_meta_168693 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3674993384767894275 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168693_aux.witness, PEqualNP.Outside.L_meta_168693_aux.h_fan, by decide,
    by decide +kernel⟩
