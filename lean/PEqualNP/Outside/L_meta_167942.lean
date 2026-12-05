import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167942_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 3]⟩,
    ⟨GateOp.and, [6, 5]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167942_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_167942 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17581828644882350079 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  exact ⟨PEqualNP.Outside.L_meta_167942_aux.witness, PEqualNP.Outside.L_meta_167942_aux.h_fan, by decide, by decide +kernel⟩
