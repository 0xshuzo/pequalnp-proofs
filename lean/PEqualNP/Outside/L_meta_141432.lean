import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141432_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [0, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_141432_aux

theorem PEqualNP.Outside.L_meta_141432 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17289225145645247146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_141432_aux.witness, PEqualNP.Outside.L_meta_141432_aux.h_fan, by decide,
    by decide +kernel⟩
