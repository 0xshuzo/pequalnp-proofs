import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155083_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_155083_aux

open PEqualNP.Outside.L_meta_155083_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155083 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17343626803708690432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
