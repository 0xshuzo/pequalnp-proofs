import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153972_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 1]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.or, [3, 5]⟩,
    ⟨GateOp.and, [7, 8]⟩,
    ⟨GateOp.not, [9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153972_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153972 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608630685437001727 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_153972_aux.witness, PEqualNP.Outside.L_meta_153972_aux.h_fan, by decide, by decide +kernel⟩
