import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155162_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_155162_aux

open PEqualNP.Outside.L_meta_155162_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321567105514536960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
