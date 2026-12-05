import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139871_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_139871_aux

theorem PEqualNP.Outside.L_meta_139871 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557430888445127210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_139871_aux.witness, PEqualNP.Outside.L_meta_139871_aux.h_fan, by decide,
    by decide +kernel⟩
