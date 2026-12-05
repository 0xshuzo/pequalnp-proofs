import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149229_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.and, [2, 0]⟩,
    ⟨GateOp.or, [8, 7]⟩,
    ⟨GateOp.and, [9, 5]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_149229_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149229 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072301758136451072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_149229_aux.witness, PEqualNP.Outside.L_meta_149229_aux.h_fan, by decide +kernel, by decide +kernel⟩
