import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141461_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_141461_aux

open PEqualNP.Outside.L_meta_141461_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141461 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113389422365696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
