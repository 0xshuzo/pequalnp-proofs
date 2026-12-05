import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143445_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143445_aux

theorem PEqualNP.Outside.L_meta_143445 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388046735081284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143445_aux.witness, PEqualNP.Outside.L_meta_143445_aux.h_fan, by decide,
    by decide +kernel⟩
