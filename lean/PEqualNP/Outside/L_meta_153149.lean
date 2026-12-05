import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153149_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.and, [8, 10]⟩,
    ⟨GateOp.not, [11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153149_aux

theorem PEqualNP.Outside.L_meta_153149 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925741520800853 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153149_aux.witness, PEqualNP.Outside.L_meta_153149_aux.h_fan, by decide,
    by decide +kernel⟩
