import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164668_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.and, [7, 10]⟩,
    ⟨GateOp.or, [0, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164668_aux

theorem PEqualNP.Outside.L_meta_164668 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382741473962 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164668_aux.witness, PEqualNP.Outside.L_meta_164668_aux.h_fan, by decide,
    by decide +kernel⟩
