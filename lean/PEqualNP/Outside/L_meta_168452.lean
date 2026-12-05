import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168452_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.or, [8, 10]⟩,
    ⟨GateOp.not, [11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168452_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_168452 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459528347070889984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_168452_aux.witness, PEqualNP.Outside.L_meta_168452_aux.h_fan, by decide, by decide +kernel⟩
