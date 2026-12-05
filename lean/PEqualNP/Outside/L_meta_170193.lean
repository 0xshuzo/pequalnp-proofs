import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170193_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 0]⟩,
    ⟨GateOp.and, [6, 3]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 4]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170193_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170193 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1239334323315998720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_170193_aux.witness, PEqualNP.Outside.L_meta_170193_aux.h_fan, by decide +kernel, by decide +kernel⟩
