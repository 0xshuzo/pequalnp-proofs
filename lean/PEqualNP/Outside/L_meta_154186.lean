import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154186_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.and, [6, 1]⟩,
    ⟨GateOp.and, [7, 3]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 5]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_154186_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_154186 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746783779444752384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_154186_aux.witness, PEqualNP.Outside.L_meta_154186_aux.h_fan, by decide, by decide +kernel⟩
