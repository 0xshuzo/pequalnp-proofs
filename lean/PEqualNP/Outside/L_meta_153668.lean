import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153668_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [4, 3]⟩,
    ⟨GateOp.or, [7, 1]⟩,
    ⟨GateOp.and, [2, 8]⟩,
    ⟨GateOp.or, [6, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153668_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153668 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085031965294784704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_153668_aux.witness, PEqualNP.Outside.L_meta_153668_aux.h_fan, by decide +kernel, by decide +kernel⟩
