import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151612_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151612_aux

theorem PEqualNP.Outside.L_meta_151612 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389323126907600883 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151612_aux.witness, PEqualNP.Outside.L_meta_151612_aux.h_fan, by decide,
    by decide +kernel⟩
