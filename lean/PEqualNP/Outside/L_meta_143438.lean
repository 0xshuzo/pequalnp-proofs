import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143438_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143438_aux

theorem PEqualNP.Outside.L_meta_143438 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143438_aux.witness, PEqualNP.Outside.L_meta_143438_aux.h_fan, by decide,
    by decide +kernel⟩
