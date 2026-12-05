import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167482_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167482_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167482 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389309108147716095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_167482_aux.witness, PEqualNP.Outside.L_meta_167482_aux.h_fan, by decide +kernel, by decide +kernel⟩
