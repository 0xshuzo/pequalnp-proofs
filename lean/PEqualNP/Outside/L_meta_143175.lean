import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143175_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.and, [1, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143175_aux

theorem PEqualNP.Outside.L_meta_143175 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082074056916992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143175_aux.witness, PEqualNP.Outside.L_meta_143175_aux.h_fan, by decide,
    by decide +kernel⟩
