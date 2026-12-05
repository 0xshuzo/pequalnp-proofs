import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149339_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 5]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.and, [9, 8]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149339_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149339 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (83886080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149339_aux.witness, PEqualNP.Outside.L_meta_149339_aux.h_fan, by decide +kernel, by decide +kernel⟩
