import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159416_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [9, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_159416_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_159416 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221484599313301504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_159416_aux.witness, PEqualNP.Outside.L_meta_159416_aux.h_fan, by decide +kernel, by decide +kernel⟩
