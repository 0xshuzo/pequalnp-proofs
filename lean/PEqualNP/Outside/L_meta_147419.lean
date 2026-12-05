import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147419_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩,
    ⟨GateOp.or, [8, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_147419_aux

theorem PEqualNP.Outside.L_meta_147419 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966636076662476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_147419_aux.witness, PEqualNP.Outside.L_meta_147419_aux.h_fan, by decide,
    by decide +kernel⟩
