import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149096_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_149096_aux

open PEqualNP.Outside.L_meta_149096_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838334147309862912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
