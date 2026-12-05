import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155148_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_155148_aux

open PEqualNP.Outside.L_meta_155148_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155148 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600442459326600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
