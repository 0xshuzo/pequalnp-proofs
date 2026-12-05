import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142942_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142942_aux

open PEqualNP.Outside.L_meta_142942_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142942 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197783015559449736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
