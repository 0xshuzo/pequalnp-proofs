import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155955_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.and, [4, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_155955_aux

theorem PEqualNP.Outside.L_meta_155955 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603027283968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_155955_aux.witness, PEqualNP.Outside.L_meta_155955_aux.h_fan, by decide,
    by decide +kernel⟩
