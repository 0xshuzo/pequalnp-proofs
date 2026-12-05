import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143398_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [1, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143398_aux

theorem PEqualNP.Outside.L_meta_143398 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395263262608589 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143398_aux.witness, PEqualNP.Outside.L_meta_143398_aux.h_fan, by decide,
    by decide +kernel⟩
