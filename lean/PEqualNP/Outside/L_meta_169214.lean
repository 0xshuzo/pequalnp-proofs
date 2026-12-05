import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169214_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 0]⟩,
    ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [3, 7]⟩,
    ⟨GateOp.and, [8, 6]⟩,
    ⟨GateOp.or, [9, 5]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169214_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169214 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073608939520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_169214_aux.witness, PEqualNP.Outside.L_meta_169214_aux.h_fan, by decide +kernel, by decide +kernel⟩
