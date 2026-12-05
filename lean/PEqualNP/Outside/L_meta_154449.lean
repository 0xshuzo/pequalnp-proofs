import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [1, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154449_aux

theorem PEqualNP.Outside.L_meta_154449 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14830353572089036799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_154449_aux.witness, PEqualNP.Outside.L_meta_154449_aux.h_fan, by decide,
    by decide +kernel⟩
