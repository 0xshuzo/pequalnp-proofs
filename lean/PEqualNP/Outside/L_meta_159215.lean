import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159215_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [8, 4]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159215_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_159215 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537960135065600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_159215_aux.witness, PEqualNP.Outside.L_meta_159215_aux.h_fan, by decide, by decide +kernel⟩
