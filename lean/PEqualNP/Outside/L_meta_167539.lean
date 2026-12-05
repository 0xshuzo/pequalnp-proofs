import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167539_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167539_aux

theorem PEqualNP.Outside.L_meta_167539 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1153009465537069056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167539_aux.witness, PEqualNP.Outside.L_meta_167539_aux.h_fan, by decide,
    by decide +kernel⟩
