import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154100_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.or, [6, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154100_aux

theorem PEqualNP.Outside.L_meta_154100 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073456775406 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_154100_aux.witness, PEqualNP.Outside.L_meta_154100_aux.h_fan, by decide,
    by decide +kernel⟩
