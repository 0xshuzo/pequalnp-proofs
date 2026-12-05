import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141351_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_141351_aux

open PEqualNP.Outside.L_meta_141351_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (47850748904079360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
