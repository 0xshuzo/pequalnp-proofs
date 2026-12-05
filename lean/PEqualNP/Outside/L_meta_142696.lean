import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142696_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_142696_aux

theorem PEqualNP.Outside.L_meta_142696 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196768366456166399 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_142696_aux.witness, PEqualNP.Outside.L_meta_142696_aux.h_fan, by decide,
    by decide +kernel⟩
