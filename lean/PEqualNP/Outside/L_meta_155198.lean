import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155198_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [2]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_155198_aux

open PEqualNP.Outside.L_meta_155198_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940362382806648968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
