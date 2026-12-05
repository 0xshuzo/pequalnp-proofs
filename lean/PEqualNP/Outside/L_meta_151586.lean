import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151586_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.and, [9, 10]⟩,
    ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.and, [6, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151586_aux

theorem PEqualNP.Outside.L_meta_151586 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9943947979549310976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151586_aux.witness, PEqualNP.Outside.L_meta_151586_aux.h_fan, by decide,
    by decide +kernel⟩
