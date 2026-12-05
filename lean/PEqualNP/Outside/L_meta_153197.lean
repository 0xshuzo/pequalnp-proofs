import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153197_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [8, 3]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153197_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249940522892429448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153197_aux.witness, PEqualNP.Outside.L_meta_153197_aux.h_fan, by decide, by decide +kernel⟩
