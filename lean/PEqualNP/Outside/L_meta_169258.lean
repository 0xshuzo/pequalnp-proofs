import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169258_aux

theorem PEqualNP.Outside.L_meta_169258 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600442863558816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169258_aux.witness, PEqualNP.Outside.L_meta_169258_aux.h_fan, by decide,
    by decide +kernel⟩
