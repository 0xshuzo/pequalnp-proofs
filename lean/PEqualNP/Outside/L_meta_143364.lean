import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143364_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [0, 4]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.and, [6, 7]⟩,
    ⟨GateOp.or, [8, 3]⟩
  ], 9⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_143364_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_143364 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899275117068200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_143364_aux.witness, PEqualNP.Outside.L_meta_143364_aux.h_fan, by decide, by decide +kernel⟩
