import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158752_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 1]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.or, [9, 3]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158752_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158752 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899584354713344 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_158752_aux.witness, PEqualNP.Outside.L_meta_158752_aux.h_fan, by decide +kernel, by decide +kernel⟩
