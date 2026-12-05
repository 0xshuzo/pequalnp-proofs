import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156359_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_156359_aux

theorem PEqualNP.Outside.L_meta_156359 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15420278944628211711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_156359_aux.witness, PEqualNP.Outside.L_meta_156359_aux.h_fan, by decide,
    by decide +kernel⟩
