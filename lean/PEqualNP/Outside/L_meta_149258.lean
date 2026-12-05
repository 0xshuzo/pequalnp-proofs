import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149258_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [0]⟩,
    ⟨GateOp.not, [3]⟩,
    ⟨GateOp.or, [4, 2]⟩,
    ⟨GateOp.and, [8, 7]⟩,
    ⟨GateOp.or, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149258_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149258 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766124483237365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149258_aux.witness, PEqualNP.Outside.L_meta_149258_aux.h_fan, by decide +kernel, by decide +kernel⟩
