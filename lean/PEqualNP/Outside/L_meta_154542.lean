import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154542_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.and, [3, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154542_aux

theorem PEqualNP.Outside.L_meta_154542 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699823951668855808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_154542_aux.witness, PEqualNP.Outside.L_meta_154542_aux.h_fan, by decide,
    by decide +kernel⟩
