import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152109_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_152109_aux

open PEqualNP.Outside.L_meta_152109_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152109 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8830452763146 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
