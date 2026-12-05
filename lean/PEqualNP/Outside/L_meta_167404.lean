import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167404_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.and, [0, 9]⟩,
    ⟨GateOp.not, [10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167404_aux

theorem PEqualNP.Outside.L_meta_167404 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6194514333259486719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167404_aux.witness, PEqualNP.Outside.L_meta_167404_aux.h_fan, by decide,
    by decide +kernel⟩
