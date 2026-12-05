import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153008_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.and, [7, 1]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [9, 1]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153008_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153008 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14450019894295317708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_153008_aux.witness, PEqualNP.Outside.L_meta_153008_aux.h_fan, by decide, by decide +kernel⟩
