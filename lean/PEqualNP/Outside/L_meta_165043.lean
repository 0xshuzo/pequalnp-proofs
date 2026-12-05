import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165043_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.or, [8, 9]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [1, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165043_aux

theorem PEqualNP.Outside.L_meta_165043 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967641551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165043_aux.witness, PEqualNP.Outside.L_meta_165043_aux.h_fan, by decide,
    by decide +kernel⟩
