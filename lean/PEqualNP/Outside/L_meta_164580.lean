import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164580_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.or, [9, 3]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164580_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164580 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967903092015091 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164580_aux.witness, PEqualNP.Outside.L_meta_164580_aux.h_fan, by decide +kernel, by decide +kernel⟩
