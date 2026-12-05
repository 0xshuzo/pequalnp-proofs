import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166641_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [9, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166641_aux

theorem PEqualNP.Outside.L_meta_166641 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611421100802248463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166641_aux.witness, PEqualNP.Outside.L_meta_166641_aux.h_fan, by decide,
    by decide +kernel⟩
