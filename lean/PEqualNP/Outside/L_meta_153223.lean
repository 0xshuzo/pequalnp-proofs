import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153223_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 2]⟩,
    ⟨GateOp.and, [6, 4]⟩,
    ⟨GateOp.not, [1]⟩,
    ⟨GateOp.or, [8, 5]⟩,
    ⟨GateOp.or, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_153223_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_153223 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072429450035 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_153223_aux.witness, PEqualNP.Outside.L_meta_153223_aux.h_fan, by decide, by decide +kernel⟩
