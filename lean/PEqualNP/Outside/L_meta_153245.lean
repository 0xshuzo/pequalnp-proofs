import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153245_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 5]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153245_aux

theorem PEqualNP.Outside.L_meta_153245 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365862575249489920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153245_aux.witness, PEqualNP.Outside.L_meta_153245_aux.h_fan, by decide,
    by decide +kernel⟩
