import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169150_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.and, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169150_aux

theorem PEqualNP.Outside.L_meta_169150 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198715459686608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169150_aux.witness, PEqualNP.Outside.L_meta_169150_aux.h_fan, by decide,
    by decide +kernel⟩
