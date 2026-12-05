import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143350_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [4, 5]⟩,
    ⟨GateOp.and, [8, 3]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143350_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143350 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988955990425600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_143350_aux.witness, PEqualNP.Outside.L_meta_143350_aux.h_fan, by decide, by decide +kernel⟩
