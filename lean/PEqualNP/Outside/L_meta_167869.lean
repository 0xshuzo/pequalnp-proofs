import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167869_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [6, 10]⟩,
    ⟨GateOp.and, [1, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167869_aux

theorem PEqualNP.Outside.L_meta_167869 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14178673873029170180 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167869_aux.witness, PEqualNP.Outside.L_meta_167869_aux.h_fan, by decide,
    by decide +kernel⟩
