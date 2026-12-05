import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160971_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_160971_aux

theorem PEqualNP.Outside.L_meta_160971 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432332552321630208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_160971_aux.witness, PEqualNP.Outside.L_meta_160971_aux.h_fan, by decide,
    by decide +kernel⟩
