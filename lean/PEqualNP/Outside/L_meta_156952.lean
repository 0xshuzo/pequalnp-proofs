import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156952_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.or, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156952_aux

theorem PEqualNP.Outside.L_meta_156952 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281397667364778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156952_aux.witness, PEqualNP.Outside.L_meta_156952_aux.h_fan, by decide,
    by decide +kernel⟩
