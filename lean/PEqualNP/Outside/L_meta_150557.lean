import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150557_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [3, 7]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150557_aux

theorem PEqualNP.Outside.L_meta_150557 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47850750335778815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150557_aux.witness, PEqualNP.Outside.L_meta_150557_aux.h_fan, by decide,
    by decide +kernel⟩
