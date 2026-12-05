import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150583_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150583_aux

theorem PEqualNP.Outside.L_meta_150583 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196953082966900735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150583_aux.witness, PEqualNP.Outside.L_meta_150583_aux.h_fan, by decide,
    by decide +kernel⟩
