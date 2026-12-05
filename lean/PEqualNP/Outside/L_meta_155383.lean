import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155383_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [5, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [11, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155383_aux

open PEqualNP.Outside.L_meta_155383_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155383 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135463366655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
