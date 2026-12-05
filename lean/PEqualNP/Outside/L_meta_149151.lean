import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149151_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.and, [3, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149151_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149151 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71795906847912959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149151_aux.witness, PEqualNP.Outside.L_meta_149151_aux.h_fan, by decide +kernel, by decide +kernel⟩
