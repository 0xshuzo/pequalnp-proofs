import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154126_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154126_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154126 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574448952835093503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_154126_aux.witness, PEqualNP.Outside.L_meta_154126_aux.h_fan, by decide +kernel, by decide +kernel⟩
