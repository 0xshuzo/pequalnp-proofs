import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152044_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152044_aux

open PEqualNP.Outside.L_meta_152044_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152044 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080880403496042495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
