import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141727_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.and, [7, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_141727_aux

theorem PEqualNP.Outside.L_meta_141727 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764695483964456960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_141727_aux.witness, PEqualNP.Outside.L_meta_141727_aux.h_fan, by decide,
    by decide +kernel⟩
