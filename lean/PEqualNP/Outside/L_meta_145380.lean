import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145380_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [3, 6]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [5, 8]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_145380_aux

theorem PEqualNP.Outside.L_meta_145380 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908604322283520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_145380_aux.witness, PEqualNP.Outside.L_meta_145380_aux.h_fan, by decide,
    by decide +kernel⟩
