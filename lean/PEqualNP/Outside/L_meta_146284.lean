import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.or, [7, 9]⟩,
    ⟨GateOp.or, [6, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146284_aux

theorem PEqualNP.Outside.L_meta_146284 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384443696165857826 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146284_aux.witness, PEqualNP.Outside.L_meta_146284_aux.h_fan, by decide,
    by decide +kernel⟩
