import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167152_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.or, [6, 3]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167152_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_167152 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189048503697359 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_167152_aux.witness, PEqualNP.Outside.L_meta_167152_aux.h_fan, by decide, by decide +kernel⟩
