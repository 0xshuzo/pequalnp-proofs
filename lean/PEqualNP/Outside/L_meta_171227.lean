import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171227_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.or, [5, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_171227_aux

theorem PEqualNP.Outside.L_meta_171227 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072640053312 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_171227_aux.witness, PEqualNP.Outside.L_meta_171227_aux.h_fan, by decide,
    by decide +kernel⟩
