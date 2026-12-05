import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153171_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153171_aux

theorem PEqualNP.Outside.L_meta_153171 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281251638476680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153171_aux.witness, PEqualNP.Outside.L_meta_153171_aux.h_fan, by decide,
    by decide +kernel⟩
