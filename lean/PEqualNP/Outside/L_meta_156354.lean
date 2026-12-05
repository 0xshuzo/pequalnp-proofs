import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156354_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.and, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156354_aux

theorem PEqualNP.Outside.L_meta_156354 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71776849221386400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156354_aux.witness, PEqualNP.Outside.L_meta_156354_aux.h_fan, by decide,
    by decide +kernel⟩
