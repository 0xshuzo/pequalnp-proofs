import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155108_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_155108_aux

open PEqualNP.Outside.L_meta_155108_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155108 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5782710157351845888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
