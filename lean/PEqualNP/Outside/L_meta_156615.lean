import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156615_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 3]⟩,
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156615_aux

theorem PEqualNP.Outside.L_meta_156615 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12317532932837276400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156615_aux.witness, PEqualNP.Outside.L_meta_156615_aux.h_fan, by decide,
    by decide +kernel⟩
