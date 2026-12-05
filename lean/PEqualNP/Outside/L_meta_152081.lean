import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152081_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_152081_aux

open PEqualNP.Outside.L_meta_152081_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152081 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085032170745811152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
