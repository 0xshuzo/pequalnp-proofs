import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168296_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.and, [6, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168296_aux

theorem PEqualNP.Outside.L_meta_168296 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445805816628882090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168296_aux.witness, PEqualNP.Outside.L_meta_168296_aux.h_fan, by decide,
    by decide +kernel⟩
