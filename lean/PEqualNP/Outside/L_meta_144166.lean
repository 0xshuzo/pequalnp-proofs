import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144166_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [1, 8]⟩,
    ⟨GateOp.and, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_144166_aux

theorem PEqualNP.Outside.L_meta_144166 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14747824963728362666 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_144166_aux.witness, PEqualNP.Outside.L_meta_144166_aux.h_fan, by decide,
    by decide +kernel⟩
