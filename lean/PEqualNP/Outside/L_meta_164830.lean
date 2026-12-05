import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164830_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.or, [4, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_164830_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164830 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446500716567527424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_164830_aux.witness, PEqualNP.Outside.L_meta_164830_aux.h_fan, by decide +kernel, by decide +kernel⟩
