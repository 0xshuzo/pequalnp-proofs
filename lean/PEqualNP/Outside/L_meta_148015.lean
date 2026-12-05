import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148015_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [5, 1]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_148015_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148015 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446620447370841871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_148015_aux.witness, PEqualNP.Outside.L_meta_148015_aux.h_fan, by decide +kernel, by decide +kernel⟩
