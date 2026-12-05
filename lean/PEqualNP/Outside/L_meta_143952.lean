import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143952_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_143952_aux

open PEqualNP.Outside.L_meta_143952_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143952 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085367506169757695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
