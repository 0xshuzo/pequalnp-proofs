import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [8, 10]⟩,
    ⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [3, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153076_aux

theorem PEqualNP.Outside.L_meta_153076 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374702975768595456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153076_aux.witness, PEqualNP.Outside.L_meta_153076_aux.h_fan, by decide,
    by decide +kernel⟩
