import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151314_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.and, [3, 0]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [5, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_151314_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151314 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17505758864195190784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_151314_aux.witness, PEqualNP.Outside.L_meta_151314_aux.h_fan, by decide +kernel, by decide +kernel⟩
