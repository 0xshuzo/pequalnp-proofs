import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164899_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [9, 3]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164899_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164899 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374892092624273152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164899_aux.witness, PEqualNP.Outside.L_meta_164899_aux.h_fan, by decide +kernel, by decide +kernel⟩
