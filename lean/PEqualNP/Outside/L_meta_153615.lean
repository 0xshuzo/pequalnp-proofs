import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153615_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.or, [2, 8]⟩,
    ⟨GateOp.and, [9, 7]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153615_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153615 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208003256320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153615_aux.witness, PEqualNP.Outside.L_meta_153615_aux.h_fan, by decide +kernel, by decide +kernel⟩
