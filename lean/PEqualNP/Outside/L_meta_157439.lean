import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157439_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 2]⟩,
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.or, [6, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_157439_aux

theorem PEqualNP.Outside.L_meta_157439 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17870236961394906581 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_157439_aux.witness, PEqualNP.Outside.L_meta_157439_aux.h_fan, by decide,
    by decide +kernel⟩
