import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168108_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [3, 1]⟩,
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.not, [8]⟩,
    ⟨GateOp.and, [9, 7]⟩,
    ⟨GateOp.and, [5, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_168108_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168108 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (146929937842962432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  exact ⟨PEqualNP.Outside.L_meta_168108_aux.witness, PEqualNP.Outside.L_meta_168108_aux.h_fan, by decide +kernel, by decide +kernel⟩
