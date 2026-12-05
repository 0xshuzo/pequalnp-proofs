import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159237_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.and, [5, 8]⟩,
    ⟨GateOp.or, [7, 11]⟩,
    ⟨GateOp.or, [10, 12]⟩
  ], 13⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159237_aux

theorem PEqualNP.Outside.L_meta_159237 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899635827473408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159237_aux.witness, PEqualNP.Outside.L_meta_159237_aux.h_fan, by decide,
    by decide +kernel⟩
