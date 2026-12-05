import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152475_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [10, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152475_aux

theorem PEqualNP.Outside.L_meta_152475 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463698241060864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_152475_aux.witness, PEqualNP.Outside.L_meta_152475_aux.h_fan, by decide,
    by decide +kernel⟩
