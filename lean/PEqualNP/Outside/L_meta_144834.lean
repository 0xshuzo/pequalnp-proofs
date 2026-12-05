import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144834_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_144834_aux

theorem PEqualNP.Outside.L_meta_144834 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316419448853845 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_144834_aux.witness, PEqualNP.Outside.L_meta_144834_aux.h_fan, by decide,
    by decide +kernel⟩
