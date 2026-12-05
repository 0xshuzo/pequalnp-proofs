import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168657_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [0, 8]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.and, [7, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168657_aux

theorem PEqualNP.Outside.L_meta_168657 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743386498072320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168657_aux.witness, PEqualNP.Outside.L_meta_168657_aux.h_fan, by decide,
    by decide +kernel⟩
