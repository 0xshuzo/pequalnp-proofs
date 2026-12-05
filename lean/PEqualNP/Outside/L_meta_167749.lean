import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167749_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [7, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167749_aux

theorem PEqualNP.Outside.L_meta_167749 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18412967079935737856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167749_aux.witness, PEqualNP.Outside.L_meta_167749_aux.h_fan, by decide,
    by decide +kernel⟩
