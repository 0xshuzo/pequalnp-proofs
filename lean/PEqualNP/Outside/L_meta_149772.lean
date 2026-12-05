import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149772_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [1, 9]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.not, [12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149772_aux

theorem PEqualNP.Outside.L_meta_149772 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689362060421051187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149772_aux.witness, PEqualNP.Outside.L_meta_149772_aux.h_fan, by decide,
    by decide +kernel⟩
