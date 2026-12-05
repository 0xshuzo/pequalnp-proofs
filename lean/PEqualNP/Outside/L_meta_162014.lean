import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162014_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [1, 7]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [10, 11]⟩,
    ⟨GateOp.or, [6, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_162014_aux

theorem PEqualNP.Outside.L_meta_162014 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389323178457235404 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_162014_aux.witness, PEqualNP.Outside.L_meta_162014_aux.h_fan, by decide,
    by decide +kernel⟩
