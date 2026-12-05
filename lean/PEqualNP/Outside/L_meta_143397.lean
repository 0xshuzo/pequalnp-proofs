import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143397_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_143397_aux

open PEqualNP.Outside.L_meta_143397_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373275741811571952 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
