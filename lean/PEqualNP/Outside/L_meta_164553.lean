import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164553_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.and, [0, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164553_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164553 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11721359831213277184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164553_aux.witness, PEqualNP.Outside.L_meta_164553_aux.h_fan, by decide +kernel, by decide +kernel⟩
