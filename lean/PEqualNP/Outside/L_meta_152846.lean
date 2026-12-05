import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152846_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_152846_aux

open PEqualNP.Outside.L_meta_152846_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152846 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297834902853451775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
