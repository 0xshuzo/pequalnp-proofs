import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169011_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [0, 7]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169011_aux

theorem PEqualNP.Outside.L_meta_169011 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422574759426007586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169011_aux.witness, PEqualNP.Outside.L_meta_169011_aux.h_fan, by decide,
    by decide +kernel⟩
