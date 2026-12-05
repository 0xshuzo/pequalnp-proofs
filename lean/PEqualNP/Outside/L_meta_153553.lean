import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153553_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_153553_aux

open PEqualNP.Outside.L_meta_153553_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838298688059867136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
