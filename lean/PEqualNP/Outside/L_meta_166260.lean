import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166260_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 0]⟩,
    ⟨GateOp.and, [5, 6]⟩,
    ⟨GateOp.or, [7, 3]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 2]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_166260_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166260 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4503668362576112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_166260_aux.witness, PEqualNP.Outside.L_meta_166260_aux.h_fan, by decide +kernel, by decide +kernel⟩
