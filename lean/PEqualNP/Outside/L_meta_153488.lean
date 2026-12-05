import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153488_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153488_aux

theorem PEqualNP.Outside.L_meta_153488 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216698428906536960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153488_aux.witness, PEqualNP.Outside.L_meta_153488_aux.h_fan, by decide,
    by decide +kernel⟩
