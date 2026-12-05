import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150501_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [1, 10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_150501_aux

open PEqualNP.Outside.L_meta_150501_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150501 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216176080699196163 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
