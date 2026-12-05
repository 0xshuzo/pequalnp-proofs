import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143447_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_143447_aux

open PEqualNP.Outside.L_meta_143447_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18384537154654240546 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
