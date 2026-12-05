import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153656_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [3, 4]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [1, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153656_aux

theorem PEqualNP.Outside.L_meta_153656 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974415764546440396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153656_aux.witness, PEqualNP.Outside.L_meta_153656_aux.h_fan, by decide,
    by decide +kernel⟩
