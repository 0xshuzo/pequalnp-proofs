import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151959_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [5, 7]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.or, [1, 9]⟩,
    ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.and, [2, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151959_aux

theorem PEqualNP.Outside.L_meta_151959 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361588567141314800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151959_aux.witness, PEqualNP.Outside.L_meta_151959_aux.h_fan, by decide,
    by decide +kernel⟩
