import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143278_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [4, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143278_aux

theorem PEqualNP.Outside.L_meta_143278 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610560000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143278_aux.witness, PEqualNP.Outside.L_meta_143278_aux.h_fan, by decide,
    by decide +kernel⟩
