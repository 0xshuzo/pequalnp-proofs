import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_165428_aux

theorem PEqualNP.Outside.L_meta_165428 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462594437939199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_165428_aux.witness, PEqualNP.Outside.L_meta_165428_aux.h_fan, by decide,
    by decide +kernel⟩
