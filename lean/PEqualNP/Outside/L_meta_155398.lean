import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155398_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_155398_aux

open PEqualNP.Outside.L_meta_155398_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155398 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374911879538593023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
