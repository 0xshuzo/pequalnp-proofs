import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143918_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [2, 6]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [6, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143918_aux

theorem PEqualNP.Outside.L_meta_143918 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592486935050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_143918_aux.witness, PEqualNP.Outside.L_meta_143918_aux.h_fan, by decide,
    by decide +kernel⟩
