import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169657_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [6, 5]⟩,
    ⟨GateOp.not, [2]⟩,
    ⟨GateOp.and, [8, 1]⟩,
    ⟨GateOp.and, [7, 9]⟩
  ], 10⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_169657_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_169657 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868082073989545984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_169657_aux.witness, PEqualNP.Outside.L_meta_169657_aux.h_fan, by decide, by decide +kernel⟩
