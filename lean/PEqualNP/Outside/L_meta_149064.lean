import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149064_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_149064_aux

open PEqualNP.Outside.L_meta_149064_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149064 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18425351099301232435 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
