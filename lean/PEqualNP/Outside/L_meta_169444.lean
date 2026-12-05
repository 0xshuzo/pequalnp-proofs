import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169444_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [6, 1]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.and, [2, 3]⟩,
    ⟨GateOp.or, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169444_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169444 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17511106974437339955 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169444_aux.witness, PEqualNP.Outside.L_meta_169444_aux.h_fan, by decide, by decide +kernel⟩
