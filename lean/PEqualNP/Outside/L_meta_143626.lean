import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143626_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_143626_aux

open PEqualNP.Outside.L_meta_143626_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143626 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967954644991999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
