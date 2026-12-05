import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146036_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.or, [6, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146036_aux

theorem PEqualNP.Outside.L_meta_146036 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384294162584445474 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_146036_aux.witness, PEqualNP.Outside.L_meta_146036_aux.h_fan, by decide,
    by decide +kernel⟩
