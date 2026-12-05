import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144392_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [2, 6]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.not, [8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_144392_aux

theorem PEqualNP.Outside.L_meta_144392 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3692739760142368575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_144392_aux.witness, PEqualNP.Outside.L_meta_144392_aux.h_fan, by decide,
    by decide +kernel⟩
