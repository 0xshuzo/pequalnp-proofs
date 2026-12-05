import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139789_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [5, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_139789_aux

theorem PEqualNP.Outside.L_meta_139789 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703915520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_139789_aux.witness, PEqualNP.Outside.L_meta_139789_aux.h_fan, by decide,
    by decide +kernel⟩
