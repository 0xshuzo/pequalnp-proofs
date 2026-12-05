import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155058_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_155058_aux

open PEqualNP.Outside.L_meta_155058_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155058 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17363048877497120245 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
