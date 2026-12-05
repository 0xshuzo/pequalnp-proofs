import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167203_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.not, [6]⟩,
    ⟨GateOp.or, [7, 5]⟩,
    ⟨GateOp.or, [0, 3]⟩,
    ⟨GateOp.and, [8, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_167203_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_167203 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818331372421890 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_167203_aux.witness, PEqualNP.Outside.L_meta_167203_aux.h_fan, by decide, by decide +kernel⟩
