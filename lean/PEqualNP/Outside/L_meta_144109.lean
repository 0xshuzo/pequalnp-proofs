import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144109_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 5]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_144109_aux

theorem PEqualNP.Outside.L_meta_144109 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511106974636310287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_144109_aux.witness, PEqualNP.Outside.L_meta_144109_aux.h_fan, by decide,
    by decide +kernel⟩
