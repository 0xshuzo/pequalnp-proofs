import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143861_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_143861_aux

open PEqualNP.Outside.L_meta_143861_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170082421407744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
