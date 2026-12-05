import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170212_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_170212_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_170212 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13907046379231890687 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_170212_aux.witness, PEqualNP.Outside.L_meta_170212_aux.h_fan, by decide, by decide +kernel⟩
