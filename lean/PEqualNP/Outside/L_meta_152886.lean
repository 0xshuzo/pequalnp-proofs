import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.and, [3, 4]⟩,
    ⟨GateOp.and, [8, 5]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_152886_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_152886 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446461494909402878 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_152886_aux.witness, PEqualNP.Outside.L_meta_152886_aux.h_fan, by decide, by decide +kernel⟩
