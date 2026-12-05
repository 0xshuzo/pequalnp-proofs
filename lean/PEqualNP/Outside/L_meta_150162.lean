import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150162_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150162_aux

theorem PEqualNP.Outside.L_meta_150162 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062524867609161856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150162_aux.witness, PEqualNP.Outside.L_meta_150162_aux.h_fan, by decide,
    by decide +kernel⟩
