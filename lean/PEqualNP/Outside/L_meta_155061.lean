import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155061_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_155061_aux

open PEqualNP.Outside.L_meta_155061_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155061 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361654727070187519 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
