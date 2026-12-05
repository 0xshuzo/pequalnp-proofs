import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150628_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.and, [1, 6]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_150628_aux

theorem PEqualNP.Outside.L_meta_150628 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (220398269842261775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_150628_aux.witness, PEqualNP.Outside.L_meta_150628_aux.h_fan, by decide,
    by decide +kernel⟩
