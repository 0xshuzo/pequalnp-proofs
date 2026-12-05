import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141353_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_141353_aux

open PEqualNP.Outside.L_meta_141353_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141353 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217017211338817536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
