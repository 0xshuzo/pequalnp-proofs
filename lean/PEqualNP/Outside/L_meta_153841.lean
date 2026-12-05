import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153841_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩,
    ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.not, [11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153841_aux

theorem PEqualNP.Outside.L_meta_153841 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1248923528725878101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153841_aux.witness, PEqualNP.Outside.L_meta_153841_aux.h_fan, by decide,
    by decide +kernel⟩
