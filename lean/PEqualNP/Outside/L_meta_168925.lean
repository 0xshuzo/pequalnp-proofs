import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168925_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 1]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168925_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168925 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073675863541 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168925_aux.witness, PEqualNP.Outside.L_meta_168925_aux.h_fan, by decide +kernel, by decide +kernel⟩
