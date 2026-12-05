import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164926_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [8, 9]⟩,
    ⟨GateOp.or, [3, 10]⟩,
    ⟨GateOp.and, [9, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164926_aux

theorem PEqualNP.Outside.L_meta_164926 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480350978441164 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164926_aux.witness, PEqualNP.Outside.L_meta_164926_aux.h_fan, by decide,
    by decide +kernel⟩
