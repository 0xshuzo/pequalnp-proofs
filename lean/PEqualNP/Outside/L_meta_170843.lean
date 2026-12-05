import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170843_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170843_aux

theorem PEqualNP.Outside.L_meta_170843 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974414884937138176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170843_aux.witness, PEqualNP.Outside.L_meta_170843_aux.h_fan, by decide,
    by decide +kernel⟩
