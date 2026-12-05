import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158339_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.and, [2, 4]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [9, 10]⟩,
    ⟨GateOp.and, [8, 11]⟩
  ], 12⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_158339_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_158339 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361376567724015615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_158339_aux.witness, PEqualNP.Outside.L_meta_158339_aux.h_fan, by decide, by decide +kernel⟩
