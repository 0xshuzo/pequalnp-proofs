import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155149_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_155149_aux

open PEqualNP.Outside.L_meta_155149_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155149 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932780505166064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
